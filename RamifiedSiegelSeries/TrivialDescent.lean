module

public import RamifiedSiegelSeries.GunjiCharacteristic
public import RamifiedSiegelSeries.TrivialInduction

/-!
# Trivial-character degree descent of the Jacquet integral

A rank-polynomial form of Gunji, arXiv:2504.17245, Theorem 4.3. Multiplication
by Y records deletion of a nonintegral pivot. The two evaluations at Y and
Y/q amount to a tridiagonal operator in the standard basis.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset MeasureTheory Filter
open scoped Topology

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {ω : F → ℂ} [Finite (Level π 1)]
    {m e : ℕ} {A : Fin m → ℕ} {α : Fin m → O} {a : O} {z : ℂ}

def rankSum {n : ℕ} (v : CVec n) (Y : ℂ) := ∑ i, Y^(n-i.val)*v i

variable [MeasurableSpace F] [MeasurableAdd F]

theorem series_eq [∀ k, Fintype (Level π k)] {μ : Measure (Sym2 (Fin m) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F m)) (hv : μ (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (A : Fin m → ℕ) (hα : ∀ i, IsUnit (α i)) :
    series hψ A α = fun σ => rankSum (uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) 1 σ) :=
  funext fun σ => funext fun Y =>
    coeff_integral hp ht hψ hl hv (diag_bound π hα (bound_sum A)) σ Y

variable {μ : Measure (Sym2 (Fin (m+1)) → F)} [μ.IsAddLeftInvariant]
    {ν : Measure (Sym2 (Fin m) → F)} [ν.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x^2=1)
    (hπ : ω (algebraMap O F π) = 1) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e)

include hl hv hl' hv' hp ht hψ hω hsq hπ hz hα ha hA

theorem rank_descent (σ : ℂ) (hr : Regular (seriesParams hψ ω z σ) (m+1)) (Y : ℂ) :
    let p := seriesParams hψ ω z σ
    let S := uncenteredSeries π μ ψ (raiseForm π A α a e) 1
    let L := uncenteredSeries π ν ψ (diagonal (diagonalData π A α)) 1
    (1-scale p (m+1)) * rankSum (S σ) Y + gunjiStep hψ ω z A α a e σ * Y * rankSum (L σ) Y =
      descent p m (rankSum (L (σ-1))) Y := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  have hc := rec_all (show Aux π ω z from ⟨hp,ht,hω,hsq,hπ,hz⟩) hψ hα ha hA σ Y hr
  simp only [Rec,series_eq hl hv hp ht hψ _ (cons_all ha hα),
    series_eq hl' hv' hp ht hψ _ hα,diag_cons] at hc
  exact hc

omit hl hv hl' hv' ht hψ hω hsq hπ hα ha hA [MeasurableSpace F] [MeasurableAdd F] [IsFractionRing O F] in
theorem regular_eventually (hψ : ConductorZero π ψ) (ω : F → ℂ) (n : ℕ) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, Regular (seriesParams hψ ω z t) n ∧
      (∀ k : ℕ, k ≤ 2*n+2 → (gunjiX π t)^2 ≠ (Nat.card (Level π 1) : ℂ)^k) := by
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  filter_upwards [(tendsto_sub_punctured s (((n:ℂ)+1)/2)).eventually
      (gunji_generic hm n (center n s))] with t hg
  have hgap : ∀ k : ℕ, k ≤ 2*n+2 → (gunjiX π t)^2 ≠ (Nat.card (Level π 1) : ℂ)^k := by
    simpa only [gunjiX,Complex.ofReal_natCast,sub_add_cancel] using hg.2.2.2.1
  refine ⟨fun i hi => ?_,hgap⟩
  simp only [seriesParams,Insertion.Params.q,hz,Complex.cpow_neg,inv_pow,← div_eq_mul_inv]
  have hx := gunjiX_ne_zero π t
  exact sub_ne_zero.mpr (fun e => hgap i hi (by
    simpa only [one_mul] using (eq_div_iff (pow_ne_zero 2 hx)).mp e))

theorem rank_descent_eventually (s : ℂ) :
    let S := uncenteredSeries π μ ψ (raiseForm π A α a e) 1
    let L := uncenteredSeries π ν ψ (diagonal (diagonalData π A α)) 1
    ∀ᶠ σ in 𝓝[≠] s,
      let p := seriesParams hψ ω z σ
      1-scale p (m+1) ≠ 0 ∧ ∀ Y, rankSum (S σ) Y =
        (descent p m (rankSum (L (σ-1))) Y -
          gunjiStep hψ ω z A α a e σ * Y * rankSum (L σ) Y) / (1-scale p (m+1)) := by
  intro S L
  filter_upwards [regular_eventually hp hz hψ ω (m+1) s] with σ h
  have hn : 1-scale (seriesParams hψ ω z σ) (m+1) ≠ 0 := h.1 _ (by omega)
  refine ⟨hn,fun Y => (eq_div_iff hn).mpr ?_⟩
  rw [mul_comm]
  exact eq_sub_of_add_eq (rank_descent hl hv hl' hv' hp ht hψ hω hsq hπ hz hα ha hA σ h.1 Y)

end RamifiedSiegelSeries.Local.Trivial
