module

public import RamifiedSiegelSeries.GunjiDescent
public import RamifiedSiegelSeries.GunjiShift

/-!
# Quadratic characteristic recursion

Degree descent as in Gunji, arXiv:2504.17245, Theorem 4.6, in
the normalization of the local Jacquet integral. The coefficient H
is the direct three-layer difference instead of a case distinction
using Hasse invariants. No global functional equation is assumed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Matrix MeasureTheory Filter Gunji
open scoped Topology

private theorem remove_completion {m : ℕ} {q X β : ℂ}
    (hq : q ≠ 0) (hx : X ≠ 0) (hb : β ≠ 0)
    (hg : ∀ k : ℕ, k ≤ 2*m+4 → X^2 ≠ q^k)
    (hm : gamma q (X/q) β m ≠ 0)
    {i : Fin (m+1)} {a b c : ℂ}
    (he : (gamma q X β (i.val+1)*b - q^(m+2)/X^2 * (gamma q X β (i.val+1)*a)) *
        gamma q (X/q) β m =
      (1-q^(m+2)/X^2) * gamma q X β (m+1) * (gamma q (X/q) β i.val * c)) :
    X^2*b - q^(m+2)*a = (X^2-q^(i.val+2))*c := by
  have hreg : Regular q X (m+1) := fun k _ hk => hg k (by omega)
  have hn : gamma q X β (i.val+1) ≠ 0 := hreg.gamma_ne hb i.succ
  have hd : (X^2-q^(m+2)) * gamma q X β (m+1) * gamma q (X/q) β i.val =
      gamma q X β (i.val+1) * gamma q (X/q) β m * (X^2-q^(i.val+2)) := by
    rw [mul_comm (X^2-_),gamma_shift hq _ m (fun _ h => hg _ (by omega)),
      mul_right_comm (gamma q X β (i.val+1)),gamma_shift hq _ i.val (fun _ h => hg _ (by omega))]
    ring
  apply mul_left_cancel₀ (mul_ne_zero hn hm)
  field_simp at he
  linear_combination he + c * hd

namespace Local
variable {m e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin (m+1)) → F)} [μ.IsAddLeftInvariant]
    {ν : Measure (Sym2 (Fin m) → F)} [ν.IsAddLeftInvariant]
    {ω : F → ℂ} {β z : ℂ} {ψ : AddChar F ℂ}
    {A : Fin m → ℕ} {α : Fin m → O} {a : O}
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e)
    [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ))

include hl hv hl' hv' hp ht hψ hω hz hα ha hA hsq hβ

set_option maxHeartbeats 1200000 in
theorem characteristic_reflected_step (s : ℂ) :
    let q : ℂ := Nat.card (Level π 1)
    let S := fun d => characteristicSeries π μ ψ (raiseForm π A α a d) ω
    let L := characteristicSeries π ν ψ (diagonal (diagonalData π A α)) ω
    ∀ᶠ σ in 𝓝[≠] s,
      let X := gunjiX π σ
      X^2 ≠ q^(m+2) ∧
      ∀ i : Fin (m+2), X^2 * S (e+2) σ i - q^(m+2) * S e σ i =
        (X^2-q^(i.val+1)) * Fin.cases 0 (L (σ-1)) i := by
  intro q S L
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb : β ≠ 0 := by
    intro h
    exact div_ne_zero (hω.nonzero (neg_ne_zero.mpr one_ne_zero)) hq
      (by rw [← hβ,h]; norm_num)
  filter_upwards [completed_descent hl hv hl' hv' hp ht hψ hω hz hα ha hA hsq hβ s,
    (tendsto_sub_punctured s (((↑(m+1 : ℕ) : ℂ)+1)/2)).eventually
      (gunji_generic hm (m+1) (center (m+1) s))] with t hd hg
  let X := gunjiX π t
  have hx := gunjiX_ne_zero π t
  have hgap : ∀ k : ℕ, k ≤ 2*m+4 → X^2 ≠ q^k := by
    simpa only [X,q,gunjiX,Complex.ofReal_natCast,sub_add_cancel,show 2*(m+1)+2=2*m+4 by omega]
      using hg.2.2.2.1
  have hsub : gunjiX π (t-1) = X/q := by
    unfold gunjiX
    rw [Complex.cpow_sub _ _ hq,Complex.cpow_one]
    rfl
  obtain ⟨h0,hg',hs⟩ := hd
  refine ⟨hgap _ (by omega),?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    have hz' : S (e+2) t 0 = q^(m+2)/X^2 * S e t 0 := by
      simpa [S,q,X,completedSeries_apply,gamma] using h0
    dsimp only [Fin.cases_zero]
    rw [hz']
    unfold X
    field_simp
    ring
  | succ i =>
    rw [Fin.cases_succ,Fin.val_succ]
    rw [hsub] at hg'
    apply remove_completion hq hx hb hgap hg' (i := i)
    simpa only [completedSeries_apply,Fin.val_succ,hsub] using hs i

/-- Descend in degree, including both endpoint sections. The missing
lower-degree indices at −1 and m+1 are extended by zero. -/
theorem characteristic_recursion (s : ℂ) :
    let q : ℂ := Nat.card (Level π 1)
    let S := characteristicSeries π μ ψ (raiseForm π A α a e) ω
    let L := characteristicSeries π ν ψ (diagonal (diagonalData π A α)) ω
    ∀ᶠ σ in 𝓝[≠] s,
      let X := gunjiX π σ
      X^2 ≠ q^(m+2) ∧
      ∀ i : Fin (m+2), S σ i =
        ((X^2-q^(i.val+1)) * Fin.cases 0 (L (σ-1)) i -
          X^2 * gunjiStep hψ ω z A α a e σ * Fin.lastCases 0 (L σ) i) / (X^2-q^(m+2)) := by
  intro q S L
  filter_upwards [characteristic_reflected_step hl hv hl' hv' hp ht hψ hω hz hα ha hA hsq hβ s]
    with t h
  obtain ⟨hx,hs⟩ := h
  refine ⟨hx,fun i => ?_⟩
  let S' := characteristicSeries π μ ψ (raiseForm π A α a (e+2)) ω
  have hdiff : S' t i - S t i = gunjiStep hψ ω z A α a e t * Fin.lastCases 0 (L t) i := by
    cases i using Fin.lastCases with
    | cast j =>
      rw [Fin.lastCases_castSucc]
      exact characteristic_two_step hl hv hl' hv' hp ht hψ hω hz hα ha hA (hsq _ hψ.map_ne) t j
    | last =>
      have ht' (d : ℕ) :
          characteristicSeries π μ ψ (raiseForm π A α a d) ω t (Fin.last (m+1)) = 1 := by
        simp only [characteristicSeries,B,tri,mulVec,dotProduct,of_apply]
        rw [Fin.sum_univ_castSucc]
        simp [b,uncenteredSeries,siegelSeries_last hl hv hp hψ hω,
          show ∀ i : Fin (m+1), ¬m < i.val by intro; omega]
      simp [S',S,ht']
  apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
  linear_combination hs i - (gunjiX π t)^2 * hdiff

end Local
end RamifiedSiegelSeries
