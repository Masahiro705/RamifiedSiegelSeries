module

public import RamifiedSiegelSeries.TrivialInitial

/-! # Raising a maximal elementary divisor and descending across a tie -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {ω : F → ℂ} [∀ i, Fintype (Level π i)]
    {m e : ℕ} {A : Fin m → ℕ} {α : Fin m → O} {a b : O} {z : ℂ}

theorem step_delta (p : Params) (hz : p.z ≠ 0) (hπ : p.pi = 1) (hA : ∀ i, A i ≤ e+1)
    (u : Fin m → ℂ) (v : ℂ) :
    stepCoefficient p u v A (e+1) + (1-scale p (m+1))*oneStepCoeff p A u v e =
      stepCoefficient p u v A e := by
  have hr : r A (e+1+2) = r A (e+1) := by
    have h (i : Fin m) : (e+1+2-A i)%2 = (e+1-A i)%2 := by have := hA i; omega
    simp only [r,h]
  have hq : p.q ≠ 0 := pow_ne_zero 2 hz
  rw [stepCoefficient,oneStepCoeff,stepCoefficient,hr,P_add_two p u (by rw [hπ,one_pow]) hA,scale]
  by_cases h : (r A (e+1)+1)%2 = 1 <;> by_cases h' : (r A (e+2)+1)%2 = 1 <;>
    simp only [U,V,h,h',show e+1+1 = e+2 from rfl,ite_true,ite_false,
      show m+1+1 = m+2 from rfl,pow_succ p.q (m+1)] <;> field_simp <;> ring

def fixHead (ρ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) where
  toFun := Fin.cons 0 (fun i => (ρ i).succ)
  invFun := Fin.cons 0 (fun i => (ρ.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

theorem fixHead_apply {B : Type*} (a : B) (u : Fin m → B) (ρ : Equiv.Perm (Fin m)) :
    (Fin.cons a u : Fin (m+1) → B) ∘ fixHead ρ = Fin.cons a (u ∘ ρ) := by
  funext i
  cases i using Fin.cases <;> simp [fixHead]

variable (H : Aux π ω z) (hψ : ConductorZero π ψ)

include H

theorem rec_advance (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a)
    (hA : ∀ i, A i ≤ e+1) (σ Y : ℂ) :
    Rec hψ ω z A α a (e+1) σ Y ↔ Rec hψ ω z A α a e σ Y := by
  let p := seriesParams hψ ω z σ
  have hπ : p.pi = 1 := by simp [p,seriesParams,H.hπ]
  have hs := series_step H.hp H.ht hψ H.hω H.hsq H.hπ H.hz hα ha hA σ Y
  have hd := step_delta p H.ne hπ hA (signs ω α) (ω (algebraMap O F (-a)))
  simp only [Rec,gunjiStep]
  apply iff_of_eq
  congr 1
  unfold p at hd
  linear_combination (1-scale (seriesParams hψ ω z σ) (m+1)) * hs +
    Y * series hψ A α σ Y * hd

theorem rec_perm (A : Fin m → ℕ) (α : Fin m → O) (a : O) (e : ℕ)
    (ρ : Equiv.Perm (Fin m)) (σ Y : ℂ) :
    Rec hψ ω z A α a e σ Y ↔ Rec hψ ω z (A ∘ ρ) (α ∘ ρ) a e σ Y := by
  have he (s : ℂ) : series hψ A α s = series hψ (A ∘ ρ) (α ∘ ρ) s :=
    funext fun y => series_perm H.hp H.ht hψ H.hω H.hsq _ _ _ _ y
  have hu : signs ω (α ∘ ρ) = signs ω α ∘ ρ := rfl
  simp only [Rec,gunjiStep,hu,step_perm]
  rw [series_perm H.hp H.ht hψ H.hω H.hsq _ _ (fixHead ρ),fixHead_apply,fixHead_apply,
    he,he (σ-1)]

end RamifiedSiegelSeries.Local.Trivial
