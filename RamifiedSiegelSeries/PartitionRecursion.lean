module

public import RamifiedSiegelSeries.PartitionInduction
public import RamifiedSiegelSeries.InsertionDifference
public import RamifiedSiegelSeries.RankRecursion

/-!
# Comparing the two recursions with a rank variable

The coefficient of `Y^(n-t)` records rank `t`. The insertion recurrence
appends a maximal entry, whereas the Jacquet recurrence places that entry
first. A simultaneous cyclic permutation of the local diagonal accounts for
this difference of conventions.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset
open scoped Classical
variable {n : ℕ}

namespace Insertion

theorem series_above_rank (p : Params) (A : Fin n → ℕ) (u : Fin n → ℂ)
    {t : ℕ} (ht : n < t) : series p A u t = 0 := by
  have he : domain A t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    apply ht.not_ge
    rw [← (mem_domain.mp hc).tail]
    exact le_trans (sum_le_sum (g := fun _ => 1) (fun _ _ => by split <;> decide)) (by simp)
  simp [series, he]

def generating (p : Params) (A : Fin n → ℕ) (u : Fin n → ℂ) (Y : ℂ) : ℂ :=
  ∑ t : Fin (n+1), Y^(n-t.val) * series p A u t.val

theorem generating_step (p : Params) (hz : p.z ≠ 0) {e : ℕ}
    (B : Fin n → ℕ) (u : Fin n → ℂ) (v Y : ℂ) (hm : ∀ i, B i ≤ e+1) :
    generating p (extend B (e+1)) (extend u v) Y =
      generating p (extend B e) (extend u v) Y +
      Local.oneStepCoeff p B u v e * Y * generating p B u Y := by
  rw [add_comm (generating _ _ _ _), ← sub_eq_iff_eq_add]
  unfold generating
  rw [← sum_sub_distrib, Fin.sum_univ_castSucc, mul_sum]
  simp_rw [← mul_sub, one_step p u v _ hz hm]
  rw [Fin.val_last,series_above_rank p B u (Nat.lt_succ_self n),mul_zero,mul_zero,add_zero]
  refine sum_congr rfl fun t _ => ?_
  rw [Fin.val_castSucc, show n+1-t.val = n-t.val+1 by omega, pow_succ]
  unfold Local.oneStepCoeff
  ring

end Insertion

namespace Local
open Matrix Insertion
variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] {p : Params} [∀ k, Fintype (Level π k)]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1))
    (hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T)

include hp hχ

private theorem periodSum_extend (A : Fin n → ℕ) (α : Fin (n+1) → O) (e h : ℕ) (Y : ℂ) :
    periodSum hψ (diagonal (diagonalData π (extend A e) α)) (generator π χ Y (n+1)) h =
    periodSum hψ (raiseForm π A (fun i => α i.castSucc) (α (Fin.last n)) e)
      (generator π χ Y (n+1)) h := by
  let b := diagonalData π A (fun i => α i.castSucc)
  let a := π ^ e * α (Fin.last n)
  have he : diagonalData π (extend A e) α = Fin.snoc b a := by
    funext i
    cases i using Fin.lastCases <;> simp [b,a,diagonalData]
  rw [he,Fin.snoc_eq_cons_rotate]
  exact (periodSum_reorder hψ hχ (generator_ramified hp hχ Y _) (Fin.cons a b) (finRotate _) h).symm

include ht hq hg hpi

/-- The two recursions give the same polynomial in the rank variable once
the unit value and the adjacent exchanges have been checked. -/
theorem periodSum_partition_of
    (unit : ∀ {m : ℕ} (u : Fin m → ℂ), (∀ i, u i ^ 2 = 1) →
      ∀ Y, generating p 0 u Y = unitProduct p u Y)
    (swap : ∀ {m e : ℕ} (A : Fin m → ℕ) (u : Fin m → ℂ) (t : ℕ) (a b : Fin m),
      a.val + 1 = b.val → A a = e+1 → A b = e → (∀ i, A i ≤ e+1) → (∀ i, u i ^ 2 = 1) →
      series p A u t = series p (A ∘ Equiv.swap a b) (u ∘ Equiv.swap a b) t)
    (Y : ℂ) {A : Fin n → ℕ} {α : Fin n → O} {h : ℕ}
    (hA : AlmostMonotone A) (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ h) :
    periodSum hψ (diagonal (diagonalData π A α)) (generator π χ Y n) (h+1) =
      generating p A (signs χ α) Y := by
  have hz : p.z ≠ 0 := fun h => (hq.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by
    simp [Params.q,h])
  let R {m : ℕ} (B : Fin m → ℕ) := ∀ (β : Fin m → O) (l : ℕ), (∀ i, IsUnit (β i)) →
    (∀ i, B i ≤ l) →
    periodSum hψ (diagonal (diagonalData π B β)) (generator π χ Y m) (l+1) =
      generating p B (signs χ β) Y
  refine valuation_induction @R ?_ ?_ ?_ A hA α h hα hm
  · intro m e B a b hab ha hb hmax ih β l hu hl
    rw [periodSum_reorder hψ hχ (generator_ramified hp hχ Y _) _ (Equiv.swap a b)]
    refine (ih (β ∘ Equiv.swap a b) l (fun _ => hu _) (fun _ => hl _)).trans ?_
    exact sum_congr rfl fun t _ => congrArg (Y^(m-t.val) * ·)
      (swap B (signs χ β) t.val a b hab ha hb hmax (fun i => hχ.2.2.1 _ (hu i).neg)).symm
  · intro m β l hu _
    rw [generator_base (A := 0) hp ht hψ hχ hq hg hpi hu (fun _ => rfl)]
    exact (unit _ (fun i => hχ.2.2.1 _ (hu i).neg) _).symm
  · intro m e B hb small lower β l hu hl
    let v := χ (algebraMap O F (-β (Fin.last m)))
    let γ := fun i : Fin m => β i.castSucc
    have hγ (i) : IsUnit (γ i) := hu _
    have hs : signs χ β = extend (signs χ γ) v := by
      funext i
      cases i using Fin.lastCases <;> simp [γ,v,signs]
    have hb' (i) : extend B e i ≤ e+1 := by
      cases i using Fin.lastCases <;> simp [hb]
    have hb'' (i) : extend B (e+1) i ≤ e+1 := by
      cases i using Fin.lastCases <;> simp [hb]
    have hx (i) : diagonalData π (extend B (e+1)) β i ∣ π^(e+1) :=
      (hu i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hb'' i)) _)
    have hl' : e+1 ≤ l := by simpa using hl (Fin.last m)
    have H := lower β (e+1) hu hb'
    rw [periodSum_extend hp hψ hχ,hs] at H
    rw [periodSum_diag_lower hp ht hψ (generator_ramified hp hχ Y _) hx hl',
      periodSum_extend hp hψ hχ, generator_step hp ht hψ hχ hq hg hpi hγ (hu _) hb,
      H, small γ (e+1) hγ hb, hs, generating_step p hz _ _ _ _ hb]

end Local
end RamifiedSiegelSeries
