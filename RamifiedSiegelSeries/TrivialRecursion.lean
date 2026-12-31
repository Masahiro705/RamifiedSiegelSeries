module

public import RamifiedSiegelSeries.TrivialTransfer

/-!
# Gunji's degree descent for the trivial character

Theorem 4.3 of arXiv:2504.17245 in the uncentered normalization.
The auxiliary tame quadratic character evaluates only the one-dimensional
Gauss sums in the explicit step coefficient. The characteristic coordinates
are the mixed-parity eigenvectors of the trivial-character U(p).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset MeasureTheory Filter Insertion
open Gunji.Trivial
open scoped Topology

variable {m : ℕ}

theorem characteristic_transfer {p : Params} {X H : ℂ}
    (hq : Gunji.Good p.q) (hx : X ≠ 0) (ht : p.T = X⁻¹)
    (hg : ∀ k : ℕ, k ≤ 2*m+4 → X^2 ≠ p.q^k) (x : CVec (m+1)) (y v : CVec m)
    (he : ∀ Y : ℂ, (1-scale p (m+1))*rankSum x Y + H*Y*rankSum y Y =
      descent p m (rankSum v) Y)
    (i : Fin (m+2)) :
    (X^2-p.q^(m+2)) * (B p.q X (m+1) *ᵥ x) i +
      X^2*H*Fin.lastCases 0 (B p.q X m *ᵥ y) i =
        (X^2-p.q^(i.val+1))*Fin.cases 0 (B p.q (X/p.q) m *ᵥ v) i := by
  have h := transfer_descent hq.1 hx ht x y v he (mix p.q X i.val)
  have hc : Fin.lastCases 0 (B p.q X m *ᵥ y) i = ∑ j, mix p.q X i.val j.val*y j := by
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      symm
      exact sum_eq_zero fun j _ => by
        simp [mix,factor,off,Gunji.b,show ¬m+1 ≤ j.val by omega,
          show ¬m+1 ≤ j.val-1 by omega]
    | cast i =>
      simp only [Fin.lastCases_castSucc,Fin.val_castSucc,mulVec,dotProduct,mix_apply]
  rw [hc,show (B p.q X (m+1) *ᵥ x) i = ∑ j, mix p.q X i.val j.val*x j by
    simp only [mulVec,dotProduct,mix_apply],h]
  have hs (j : Fin (m+1)) :=
    mix_step (i := i.val) (j := j.val) hq (hg _ (by omega)) (hg _ (by omega))
  simp only [hs]
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Fin.val_succ,Fin.cases_succ,show i.val+1 ≠ 0 by omega,ite_false,
      Nat.add_sub_cancel,mulVec,dotProduct,mix_apply,mul_sum,mul_assoc]

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {ω : F → ℂ} [Finite (Level π 1)]
    {e : ℕ} {A : Fin m → ℕ} {α : Fin m → O} {a : O} {z : ℂ}

variable [MeasurableSpace F] [MeasurableAdd F]
variable {μ : Measure (Sym2 (Fin (m+1)) → F)} [μ.IsAddLeftInvariant]
    {ν : Measure (Sym2 (Fin m) → F)} [ν.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x^2=1)
    (hπ : ω (algebraMap O F π) = 1) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e)

include hl hv hl' hv' hp ht hψ hω hsq hπ hz hα ha hA

/-- The missing lower-rank indices −1 and m+1 are extended by zero. -/
theorem characteristic_recursion (s : ℂ) :
    let q : ℂ := Nat.card (Level π 1)
    let S := characteristicSeries π μ ψ (raiseForm π A α a e)
    let L := characteristicSeries π ν ψ (diagonal (diagonalData π A α))
    ∀ᶠ σ in 𝓝[≠] s,
      let X := gunjiX π σ
      X^2 ≠ q^(m+2) ∧
      ∀ i : Fin (m+2), S σ i =
        ((X^2-q^(i.val+1))*Fin.cases 0 (L (σ-1)) i -
          X^2*gunjiStep hψ ω z A α a e σ*Fin.lastCases 0 (L σ) i) / (X^2-q^(m+2)) := by
  intro q S L
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : Gunji.Good q := by
    simpa only [Complex.ofReal_natCast,q] using
      Gunji.good_of_real (q := (Nat.card (Level π 1) : ℝ)) (by exact_mod_cast hm)
  filter_upwards [regular_eventually hp hz hψ ω (m+1) s] with σ h
  let p := seriesParams hψ ω z σ
  let X := gunjiX π σ
  have hpq : p.q = q := hz
  have ht' : p.T = X⁻¹ := Complex.cpow_neg _ _
  have hx : X^2 ≠ q^(m+2) := h.2 _ (by omega)
  have hs : gunjiX π (σ-1) = X/q := by
    unfold gunjiX
    rw [Complex.cpow_sub _ _ hq.1,Complex.cpow_one]
    rfl
  have hd := rank_descent hl hv hl' hv' hp ht hψ hω hsq hπ hz hα ha hA σ h.1
  refine ⟨hx,fun i => (eq_div_iff (sub_ne_zero.mpr hx)).mpr ?_⟩
  have he := characteristic_transfer (p := p) (hpq.symm ▸ hq) (gunjiX_ne_zero π σ) ht'
    (fun k hk => by rw [hpq];exact h.2 k (by omega)) _ _ _ hd i
  rw [hpq] at he
  rw [mul_comm]
  unfold S L characteristicSeries
  rw [hs]
  exact eq_sub_of_add_eq he

end RamifiedSiegelSeries.Local.Trivial
