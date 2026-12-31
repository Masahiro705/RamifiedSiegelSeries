module

public import RamifiedSiegelSeries.CenteredEquation

/-! # Polynomial certificates with a common denominator -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial
open scoped Classical

variable {ι σ : Type*} {z : σ → ℂ} {S : Set σ} {f g : σ → ℂ}

def IsRatio (z : σ → ℂ) (S : Set σ) (f : σ → ℂ) : Prop :=
  ∃ P D : ℂ[X], (∀ s ∈ S, D.eval (z s) ≠ 0) ∧
    ∀ s ∈ S, D.eval (z s) * f s = P.eval (z s)

theorem IsRatio.const (x : ℂ) : IsRatio z S (fun _ => x) :=
  ⟨C x,1,by simp,by simp⟩

theorem IsRatio.add (hf : IsRatio z S f) (hg : IsRatio z S g) :
    IsRatio z S (fun s => f s + g s) := by
  obtain ⟨P,D,hD,hP⟩ := hf
  obtain ⟨Q,E,hE,hQ⟩ := hg
  refine ⟨E*P+D*Q,D*E,fun s hs => by rw [eval_mul]; exact mul_ne_zero (hD s hs) (hE s hs), ?_⟩
  intro s hs
  simp only [eval_mul,eval_add,← hP s hs,← hQ s hs]
  ring

theorem IsRatio.mul (hf : IsRatio z S f) (hg : IsRatio z S g) :
    IsRatio z S (fun s => f s * g s) := by
  obtain ⟨P,D,hD,hP⟩ := hf
  obtain ⟨Q,E,hE,hQ⟩ := hg
  refine ⟨P*Q,D*E,fun s hs => by rw [eval_mul]; exact mul_ne_zero (hD s hs) (hE s hs), ?_⟩
  intro s hs
  simp only [eval_mul,← hP s hs,← hQ s hs]
  ring

theorem IsRatio.sum [Fintype ι] {a : σ → ι → ℂ}
    (ha : ∀ i, IsRatio z S (fun s => a s i)) :
    IsRatio z S (fun s => ∑ i, a s i) := by
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simpa using (IsRatio.const (z := z) (S := S) 0)
  | @insert i t hi ih => simp_rw [Finset.sum_insert hi]; exact (ha i).add ih

theorem common_denominator [Fintype ι] {a : σ → ι → ℂ}
    (ha : ∀ i, IsRatio z S (fun s => a s i)) :
    ∃ (D : ℂ[X]) (P : ι → ℂ[X]), (∀ s ∈ S, D.eval (z s) ≠ 0) ∧
      ∀ s ∈ S, ∀ i, D.eval (z s) * a s i = (P i).eval (z s) := by
  unfold IsRatio at ha
  choose p d hd hp using ha
  let D := ∏ i, d i
  have hh (i : ι) : d i ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose r hr using hh
  refine ⟨D,fun i => r i * p i,?_,?_⟩
  · intro s hs
    rw [show D = _ from rfl, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i s hs
  · intro s hs i
    rw [hr i,eval_mul,eval_mul,← hp i s hs]
    ring

theorem common_matrix [Fintype ι] {A : σ → Matrix ι ι ℂ}
    (ha : ∀ i j, IsRatio z S (fun s => A s i j)) :
    ∃ (D : ℂ[X]) (P : Matrix ι ι ℂ[X]), (∀ s ∈ S, D.eval (z s) ≠ 0) ∧
      ∀ s ∈ S, D.eval (z s) • A s = P.map (eval (z s)) := by
  obtain ⟨D,p,hd,hp⟩ := common_denominator
    (a := fun s (ij : ι × ι) => A s ij.1 ij.2) (fun i => ha i.1 i.2)
  exact ⟨D,Matrix.of fun i j => p (i,j),hd,fun s hs => Matrix.ext fun i j => hp s hs (i,j)⟩

end RamifiedSiegelSeries.Local
