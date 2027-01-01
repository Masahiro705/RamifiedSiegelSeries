module

public import RamifiedSiegelSeries.ModuleVanishPivot
public import RamifiedSiegelSeries.JacquetPolynomial
import RamifiedSiegelSeries.FiniteCoefficient
import RamifiedSiegelSeries.StablePolynomial

/-!
# Exceptional zeros of the ramified Siegel series

At a point of absolute parameter q^(-r) with the specified two signs, the
generating section is the Fourier transform associated to a diagonal form
of dimension 2r. No Gram matrix of that size can represent a nonsingular
target of larger rank, even at the finite level h*n+1 for a polar bound h.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory Finset
open scoped Classical

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω χ : F → ℂ}

namespace ModuleVanish

private theorem realize (hc : TameQuadratic π χ) (δ : ℂ) (h : δ^2 = 1) :
    ∃ u : O, IsUnit u ∧ χ (algebraMap O F u) = δ := by
  rcases sq_eq_one_iff.mp h with he | he
  · exact ⟨1,isUnit_one,by rw [map_one,hc.one,he]⟩
  obtain ⟨u,hu,het⟩ := hc.2.2.2
  exact ⟨u,hu,((sq_eq_one_iff.mp (hc.2.2.1 u hu)).resolve_left het).trans he.symm⟩

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]

private theorem period_zero [∀ k, Fintype (Level π k)] (hp : Irreducible π)
    (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ) (hc : TameQuadratic π χ)
    {h : ℕ} {C : Matrix (Fin n) (Fin n) O} (hb : PolarBound π h C)
    {a b : ℕ} (hn : 2*(a+b+1) < n) {δ : ℂ} (hδ : δ^2 = 1)
    (hπ : (χ (algebraMap O F π))⁻¹ = δ * (Nat.card (Level π 1) : ℂ)⁻¹ ^ (a+b+1))
    (y : ℂ) (hy : y^2 = (rankOneGauss hψ χ (-1) * (Nat.card (Level π 1) : ℂ)^a)^2) :
    periodSum hψ C (generator π χ y n) (h*n+1) = 0 := by
  obtain ⟨v,hv,hev⟩ : ∃ v : O, IsUnit v ∧
      y = rankOneGauss hψ χ (-1) * χ (algebraMap O F v) * (Nat.card (Level π 1) : ℂ)^a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with he | he
    · exact ⟨1,isUnit_one,by rw [map_one,hc.one,mul_one,he]⟩
    obtain ⟨v,hv,hv1⟩ := realize hc (-1) (by norm_num)
    exact ⟨v,hv,by rw [hv1,he]; ring⟩
  obtain ⟨u,hu,heu⟩ := realize hc (δ * χ (algebraMap O F v))
    (by rw [mul_pow,hδ,hc.2.2.1 _ hv,one_mul])
  let l := h*n+1
  have hz : (residue π l π)^(h*n) ≠ 0 := by
    rw [← map_pow,ne_eq,residue_zero_iff]
    exact fun he => (Nat.lt_succ_self _).not_ge ((pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp he)
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have he := weight_zero (a:=a) (b:=b) (hψ.primitive hm (h*n)) (hb.map (residue π l)) hz
    (residue π l u) (residue π l v) hn
  rw [funext (generator_eq hp ht hψ hc hu hv heu hπ (n:=n) (r:=l))] at he
  rw [hev]
  exact he

variable [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

theorem uncentered_vanish
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) {h : ℕ} {C : Matrix (Fin n) (Fin n) O} (hb : PolarBound π h C)
    (hπ : (ω (algebraMap O F π))^2 = 1)
    {r a : ℕ} (hr : 0 < r) (hn : 2*r < n) (ha : a < r) (σ y : ℂ)
    (hx : (Nat.card (Level π 1) : ℂ)^(2*r) * ((Nat.card (Level π 1) : ℂ)^(-σ))^2 = 1)
    (hy : y^2 = ω (-1) * (Nat.card (Level π 1) : ℂ)^(2*a+1)) :
    ∑ t : Fin (n+1), uncenteredSeries π μ ψ C ω σ t * y^(n-t.val) = 0 := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let q : ℂ := Nat.card (Level π 1)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let χ := centered π ω n (center n σ)
  have hc : TameQuadratic π χ := hω.inducing_tame hp (inverseNorm_spec F hp) n (center n σ)
  have hcv : (χ (algebraMap O F π))⁻¹ = (ω (algebraMap O F π))⁻¹ * q^(-σ) := by
    dsimp only [χ,q]
    rw [centered_shift _ _ _ hψ.map_ne,(inverseNorm_spec F hp).2.2,Complex.ofReal_natCast,
      mul_inv,← Complex.cpow_neg]
  let δ := (χ (algebraMap O F π))⁻¹ * q^r
  have hδ : δ^2 = 1 := by
    dsimp only [δ]
    rw [hcv,mul_pow,mul_pow,inv_pow,hπ,inv_one,one_mul,← pow_mul,Nat.mul_comm r,mul_comm]
    exact hx
  let b := r-(a+1)
  have hrb : a+b+1 = r := by omega
  have hval : (χ (algebraMap O F π))⁻¹ = δ * q⁻¹ ^ (a+b+1) := by
    rw [hrb,inv_pow]
    dsimp only [δ]
    rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hq),mul_one]
  have hωχ (u : O) (hu : IsUnit u) : χ (algebraMap O F u) = ω (algebraMap O F u) :=
    inducing_unit (inverseNorm_spec F hp) _ _ hu
  have hg : rankOneGauss hψ χ (-1)^2 = ω (-1) * q := by
    rw [rankOneGauss_eq hp hψ hωχ]
    exact hω.gauss_sq hp hψ isUnit_one.neg
  have hy2 : y^2 = (rankOneGauss hψ χ (-1)*q^a)^2 := by
    rw [hy,mul_pow,hg,← pow_mul,Nat.mul_comm a 2,pow_succ]
    dsimp only [q]
    ring
  trans periodSum hψ C (generator π χ y n) (h*n+1)
  · have hb' := hb.mono (show h ≤ h*n from Nat.le_mul_of_pos_right _ (lt_trans (Nat.mul_pos (by decide) hr) hn))
    have he (t : Fin (n+1)) : uncenteredSeries π μ ψ C ω σ t * y^(n-t.val) =
        y^(n-t.val) * periodSum hψ C (standardSection π χ t) (h*n+1) := by
      rw [uncenteredSeries,siegelSeries_eq_periodSum hl hv hp ht hω hψ hb',mul_comm]
      rfl
    simp only [he,periodSum,weightedSum,sectionWeight,generator,sum_mul,mul_sum,mul_assoc]
    exact sum_comm
  · exact period_zero hp ht hψ hc hb (a:=a) (b:=b) (by rwa [hrb]) hδ hval y hy2

end ModuleVanish

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i))

/-- All four choices of signs at every pair 0 ≤ a < r with 2r < n. -/
theorem jacquetPolynomial_vanish (hπ : (ω (algebraMap O F π))^2 = 1)
    {r a : ℕ} (hr : 0 < r) (hn : 2*r < n) (ha : a < r) (x y : ℂ)
    (hx : (Nat.card (Level π 1) : ℂ)^(2*r) * x^2 = 1)
    (hy : y^2 = ω (-1) * (Nat.card (Level π 1) : ℂ)^(2*a+1)) :
    ∑ t : Fin (n+1), (jacquetPolynomial hl hv hp ht hψ hω A α hα t).eval x * y^(n-t.val) = 0 := by
  let q : ℂ := Nat.card (Level π 1)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq1 : q ≠ 1 := by
    dsimp only [q]
    exact_mod_cast (residue_card_gt_one (π:=π)
      (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)).ne'
  have hx0 : x ≠ 0 := by intro he; simp [he] at hx
  let σ := -(Complex.log x / Complex.log q)
  have hσ : q ^ (-σ) = x := by
    have hlq : Complex.log q ≠ 0 := by
      intro he
      apply hq1
      rw [← Complex.exp_log hq,he,Complex.exp_zero]
    dsimp only [σ]
    rw [neg_neg,Complex.cpow_def_of_ne_zero hq,mul_div_cancel₀ _ hlq,Complex.exp_log hx0]
  have hm (i : Fin n) : A i ≤ ∑ j, A j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hb : PolarBound π (∑ j, A j) (diagonal (diagonalData π A α)) :=
    PolarBound.diag_of_dvd ht (fun i =>
      (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hm i)) _))
  dsimp only [q] at hσ
  rw [← hσ] at hx ⊢
  simp only [jacquetPolynomial_eval]
  exact ModuleVanish.uncentered_vanish hl hv hp ht hψ hω hb hπ hr hn ha σ y hx hy

end RamifiedSiegelSeries.Local
