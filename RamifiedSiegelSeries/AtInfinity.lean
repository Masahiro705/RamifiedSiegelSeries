module

public import RamifiedSiegelSeries.ExplicitEquation
public import RamifiedSiegelSeries.WalkBalance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The integral limit of the local intertwining operator (§14.2)

At X = q⁻ˢ = 0 the reversed first row is concentrated at its endpoint.
The commuting walk is independent of s, so the limit for every entry
follows from that for the first row. The same argument, applied to the
spectral product, determines the endpoint of every Krawtchouk column.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.AtInfinity
open Finset Matrix Filter
open scoped Topology

variable {q : ℝ} {n j : ℕ} {α : Type*} {l : Filter α} {u : α → ℂ}

private theorem poch_small {v : α → ℂ} (hv : Tendsto v l (𝓝 0)) (b : ℂ) (m : ℕ) :
    Tendsto (fun t => cPoch b (v t) m) l (𝓝 1) := by
  induction m with
  | zero => simpa [cPoch] using (tendsto_const_nhds : Tendsto (fun _ : α => (1:ℂ)) l (𝓝 1))
  | succ m ih =>
    simpa only [cPoch, Normalization.poch_succ, zero_mul, sub_zero, mul_one] using
      ih.mul ((tendsto_const_nhds (x := (1:ℂ))).sub (hv.mul_const (b^m)))

theorem tendsto_lambda (hu : Tendsto (fun t => (u t)⁻¹) l (𝓝 0)) (q : ℝ) (n : ℕ) :
    Tendsto (fun t => fullLambdaZero q (u t) n) l (𝓝 1) := by
  have hp (a b : ℂ) (m : ℕ) : Tendsto (fun t => cPoch b (a/(u t)) m) l (𝓝 1) := by
    apply poch_small
    simpa [div_eq_mul_inv] using hu.const_mul a
  unfold fullLambdaZero
  by_cases hn : n%2 = 0
  · simp only [hn, ite_true, cLambdaZero, Normalization.lambdaZero,
      div_mul_eq_div_div_swap]
    have h := (hp (1/q) (Normalization.base q : ℂ) (n/2)).div (hp 1 ((q:ℂ)^2) (n/2)) one_ne_zero
    rw [div_one] at h
    exact h
  · simp only [ite_eq_right hn, oddLambdaZero]
    simpa only [div_one] using! (hp ((q:ℂ)^2)⁻¹ ((q:ℂ)^2)⁻¹ (n/2)).div
      (hp q ((q:ℂ)^2) (n/2)) one_ne_zero

/-- The eigenvalue after the common factor βⁿ is removed. -/
def mode (q : ℝ) (n j : ℕ) : ℂ := (-1:ℂ)^j / (q:ℂ)^(j*(n-j))

private theorem product_mode (hq : 1 < q) (hj : j ≤ n) :
    (∏ k ∈ range j, (0 - (q:ℂ)/(q:ℂ)^n * ((q:ℂ)^2)^k)) = mode q n j := by
  have he : j + (∑ k ∈ range j, k) * 2 + j*(n-j) = n*j := by
    rw [sum_range_id_mul_two, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    rw [Nat.mul_one, Nat.mul_comm n j, Nat.add_sub_of_le (by nlinarith : j ≤ j*j)]
    exact Nat.add_sub_of_le (Nat.mul_le_mul_left j hj)
  have hn := Full.nz hq
  simp only [show ∀ a : ℂ, 0-a = -1*a by simp, prod_mul_distrib,prod_const,card_range,
    prod_pow_eq_pow_sum, div_pow, ← pow_mul]
  rw [mode, div_eq_mul_inv, div_eq_mul_inv]
  have h := congrArg (fun i : ℕ => (q:ℂ)^i) he
  simp only [pow_add, mul_comm (∑ k ∈ range j, k) 2] at h
  field_simp
  rw [← Finset.mul_sum, h]

private theorem den_small (hu : Tendsto (fun t => (u t)⁻¹) l (𝓝 0)) (q : ℝ) (n j : ℕ) :
    Tendsto (fun t => cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u t)) j) l (𝓝 1) := by
  apply poch_small
  simp_rw [div_mul_eq_div_div]
  simpa only [mul_zero,div_eq_mul_inv] using! hu.const_mul ((q:ℂ)/(q:ℂ)^n)

theorem tendsto_ratio (hq : 1 < q) (hu : Tendsto (fun t => (u t)⁻¹) l (𝓝 0))
    (hn : ∀ᶠ t in l, u t ≠ 0) (hj : j ≤ n) :
    Tendsto (fun t => fullRatio q (u t) n j) l (𝓝 (mode q n j)) := by
  have ht := tendsto_finsetProd (range j) fun k _ =>
    hu.sub (tendsto_const_nhds (x := (q:ℂ)/(q:ℂ)^n * ((q:ℂ)^2)^k))
  rw [product_mode hq hj] at ht
  have hd := ht.div (den_small hu q n j) one_ne_zero
  rw [div_one] at hd
  apply hd.congr'
  filter_upwards [hn] with t h
  unfold fullRatio cPoch Normalization.poch
  simp only [Pi.div_apply]
  congr 1
  rw [show (1/u t)^j = ∏ _k ∈ range j, (1/u t) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  have := Full.nz hq
  field_simp

private theorem regular (hq : 1 < q) (hu : Tendsto (fun t => (u t)⁻¹) l (𝓝 0))
    (hn : ∀ᶠ t in l, u t ≠ 0) (n : ℕ) :
    ∀ᶠ t in l, Full.Regular q (u t*q/(q:ℂ)^n) n := by
  have h0 := Full.nz hq
  have he : ∀ᶠ t in l, ∀ k : Fin n,
      (u t)⁻¹ ≠ (q:ℂ) * (q/(q:ℂ)^n) * ((q:ℂ)^2)^k.val := by
    apply eventually_all.mpr
    intro k
    exact hu.eventually_ne (Ne.symm (by positivity))
  filter_upwards [he,hn] with t h ht k hk
  apply sub_ne_zero.mpr
  intro h'
  apply h ⟨k,hk⟩
  dsimp
  rw [inv_eq_one_div,div_eq_iff ht, h']
  ring

private theorem head_limit (hq : 1 < q) (hu : Tendsto (fun t => (u t)⁻¹) l (𝓝 0))
    (hn : ∀ᶠ t in l, u t ≠ 0) (n r : ℕ) :
    Tendsto (fun t => headFactor q (u t*q/(q:ℂ)^n) r) l
      (𝓝 (if r = 0 then 1 else 0)) := by
  have h0 := Full.nz hq
  have hh (k : ℕ) :
      Tendsto (fun t => (1 - (q:ℂ)*(u t*q/(q:ℂ)^n)*((q:ℂ)^2)^k)⁻¹) l (𝓝 0) := by
    let c := (q:ℂ)*(q/(q:ℂ)^n)*((q:ℂ)^2)^k
    have hc : c ≠ 0 := by unfold c; positivity
    have h := hu.div (hu.sub_const c) (sub_ne_zero.mpr hc.symm)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [hn] with t ht
    simp only [Pi.div_apply]
    rw [← inv_div, _root_.inv_inj, div_eq_iff (inv_ne_zero ht)]
    unfold c
    field_simp
  have ht := (tendsto_finsetProd (range r) fun k _ => hh k).const_mul (cPoch ((q:ℂ)^2) q r)
  by_cases hr : r = 0
  · subst r
    simpa [headFactor,cPoch] using ht
  · simpa [headFactor,cPoch,Normalization.poch,div_eq_mul_inv,hr] using ht

private theorem row_limit (hq : 1 < q) (hu : Tendsto (fun t => (u t)⁻¹) l (𝓝 0))
    (hn : ∀ᶠ t in l, u t ≠ 0) (v : CVec n) :
    Tendsto (fun t => (fullBlock q (u t) n *ᵥ v) 0) l (𝓝 (v (Fin.last n))) := by
  have H (k : Fin (n+1)) : Tendsto (fun t => fullBlock q (u t) n 0 k * v k) l
      (𝓝 (if k = Fin.last n then v k else 0)) := by
    simp_rw [fullBlock_first]
    by_cases he : k = Fin.last n
    · subst k
      simp [headFactor,cPoch,tendsto_const_nhds]
    have hk : k.val ≠ n := fun h => he (Fin.ext h)
    by_cases hp : (n-k.val)%2 = 0
    · have hr : (n-k.val)/2 ≠ 0 := by omega
      simpa only [hp, ite_true, ite_eq_right he, ite_eq_right hr, mul_zero, zero_mul] using
        ((head_limit hq hu hn n ((n-k.val)/2)).const_mul (revWeight q n (n-k.val))).mul_const (v k)
    · simp [hp, he, tendsto_const_nhds]
  simpa only [sum_ite_eq', mem_univ, ite_true] using! tendsto_finsetSum univ fun k _ => H k

/-- The limiting matrix before restoring row weights. -/
def endpoint (q : ℝ) (n : ℕ) : Square n :=
  Matrix.of fun i j => walkPoly q n i (Pi.single j 1) (Fin.last n)

theorem block_limit (hq : 1 < q) (hu : Tendsto (fun t => (u t)⁻¹) l (𝓝 0))
    (hn : ∀ᶠ t in l, u t ≠ 0) (i j : Fin (n+1)) :
    Tendsto (fun t => fullBlock q (u t) n i j) l (𝓝 (endpoint q n i j)) := by
  apply (row_limit hq hu hn (walkPoly q n i (Pi.single j 1))).congr'
  filter_upwards [regular hq hu hn n,hn] with t hr ht
  have h := DFunLike.congr_fun (fullBlock_eq_walk hq (u t) n (fullRecurrence hq ht hr))
    (Pi.single j 1)
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h
  exact (congrFun h i).symm

/-- Closed form for the first coordinate, with the last normalized to one. -/
theorem mode_mul_first (hq : 1 < q) (hj : j ≤ n) :
    mode q n j * cFullCol q 1 n j 0 = 1 := by
  let u := fun z : ℂ => z⁻¹
  have hu : Tendsto (fun z => (u z)⁻¹) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    simpa [u] using! (tendsto_nhdsWithin_of_tendsto_nhds (s := {(0:ℂ)}ᶜ)
      (tendsto_id (α := ℂ) (x := 𝓝 0)))
  have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), u z ≠ 0 :=
    eventually_mem_nhdsWithin.mono fun _ h => inv_ne_zero h
  let v := cFullCol q 1 n j
  have h := ((tendsto_lambda hu q n).mul (tendsto_ratio hq hu hn hj)).mul_const (v 0)
  rw [one_mul] at h
  have hv : v (Fin.last n) = 1 := by simp [v,cFullCol]
  rw [← hv]
  apply tendsto_nhds_unique_of_eventuallyEq h (row_limit hq hu hn v)
  filter_upwards [regular hq hu hn n,hn,(den_small hu q n j).eventually_ne one_ne_zero]
    with t hr ht hd
  rw [full_first_eval hq ht hr hj,fullEval_poch hq ht hj hd]

/-- Integral limit with all the row factors restored. -/
def M (q : ℝ) (β : ℂ) (n : ℕ) : Square n :=
  Matrix.of fun i j => β^(n+i.val-j.val) * endpoint q n i j

/-- The finite matrix of (14.3), in the basis ordered by row dimensions.
The entry formula below can be computed without taking any limits. -/
def H (q : ℝ) (n : ℕ) : Square n := (M q (Real.sqrt q : ℂ)⁻¹ n)ᵀ

/-- The Θ of Corollary 14.3, including repeated values. -/
def theta (q : ℝ) (n j : ℕ) : ℂ := (Real.sqrt q : ℂ)⁻¹ ^ n * mode q n j

theorem sqrt_ne (hq : 1 < q) : (Real.sqrt q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans hq)).ne'

theorem M_mul_K (hq : 1 < q) (β : ℂ) (n : ℕ) :
    M q β n * fullK q β n =
      fullK q β n * Matrix.diagonal (fun j : Fin (n+1) => β^n * mode q n j) := by
  ext i j
  let v := cFullCol q 1 n j
  let r : CRow n := LinearMap.proj (Fin.last n)
  have hv : r v = mode q n j * v 0 := by
    rw [show mode q n j * v 0 = 1 from mode_mul_first hq (by omega)]
    simp [v, r, cFullCol]
  have ht := row_expansion (r.comp (walkPoly q n i)) v
  rw [Matrix.mul_diagonal]
  trans β^(n+i.val) * walk q n r v i
  · rw [walk_apply, ← LinearMap.comp_apply, ht]
    simp only [M, Matrix.mul_apply, Matrix.of_apply, endpoint, LinearMap.comp_apply,
      r, v, LinearMap.proj_apply, fullK, cFullCol,one_pow,one_mul,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel (show k.val ≤ n+i.val by omega)]
  · rw [walk_eigen hq (Nat.le_of_lt_succ j.isLt) hv,pow_add]
    simp only [fullK, Matrix.of_apply, cFullCol,Pi.smul_apply,smul_eq_mul,one_pow,one_mul]
    ring

theorem M_diagonalization (hq : 1 < q) {β : ℂ} (hβ : β ≠ 0) (n : ℕ) :
    (fullK q β n)⁻¹ * M q β n * fullK q β n =
      Matrix.diagonal (fun j : Fin (n+1) => β^n * mode q n j) := by
  rw [Matrix.mul_assoc,M_mul_K hq,Matrix.nonsing_inv_mul_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (fullK_isUnit hq hβ n))]

/-- The spectrum in the full row-space model, as a multiset identity. -/
theorem H_charpoly (hq : 1 < q) (n : ℕ) :
    (H q n).charpoly =
      ∏ j : Fin (n+1), (Polynomial.X - Polynomial.C (theta q n j)) := by
  have hb := inv_ne_zero (sqrt_ne hq)
  rw [H,Matrix.charpoly_transpose,← Matrix.charpoly_diagonal]
  unfold theta
  rw [← M_diagonalization hq hb,Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (fullK_isUnit hq hb n)), Matrix.one_mul]

def delta (ζ : ℂ) (n : ℕ) : Square n :=
  Matrix.diagonal fun i : Fin (n+1) => ζ^i.val

/-- Formula (14.4), valid for any β, with ζ = √q β. -/
theorem M_from_H (hq : 1 < q) {β : ℂ} (hβ : β ≠ 0) (n : ℕ) :
    let ζ := (Real.sqrt q : ℂ) * β
    M q β n = ζ^n • (delta ζ n * (H q n)ᵀ * delta ζ⁻¹ n) := by
  dsimp only
  ext i j
  rw [H, transpose_transpose, delta, delta, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h := sqrt_ne hq
  simp only [M, Matrix.of_apply, pow_sub₀ _ hβ (show j.val ≤ n+i.val by omega),
    pow_sub₀ _ h (show j.val ≤ n+i.val by omega), pow_add,
    inv_pow,mul_pow]
  field_simp

end RamifiedSiegelSeries.AtInfinity

namespace RamifiedSiegelSeries.Local
open AtInfinity Filter MeasureTheory
open scoped Topology

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} [Finite (Level π 1)]

theorem tendsto_spectralVar (hp : Irreducible π) :
    Tendsto (spectralVar π) (comap Complex.re atTop) (𝓝 0) := by
  let m := Nat.card (Level π 1)
  have hm : 1 < m := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : 1 < (m:ℝ) := by exact_mod_cast hm
  have h := zero_lt_one.trans hq
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply ((tendsto_rpow_atTop_of_base_gt_one _ hq).comp
    (tendsto_comap (f := Complex.re))).inv_tendsto_atTop.congr
  intro s
  change ((m:ℝ)^s.re)⁻¹ = ‖(m:ℂ)^(-s)‖
  rw [← Complex.ofReal_natCast m, Complex.norm_cpow_eq_rpow_re_of_pos h,
    Complex.neg_re,Real.rpow_neg h.le]

/-- The actual integral converges entry by entry as Re s → +∞, with
no restriction on Im s. The residue characteristic and Haar hypotheses
are exactly those of the absolute-half-plane integral comparison. -/
theorem intertwiningMatrix_limit {F : Type*} [Field F] [Algebra O F] [IsFractionRing O F]
    [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {n : ℕ} {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {β : ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ)) (i j : Fin (n+1)) :
    Tendsto (fun s => intertwiningMatrix π μ ω s i j) (comap Complex.re atTop)
      (𝓝 (AtInfinity.M (Nat.card (Level π 1) : ℝ) β n i j)) := by
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : 1 < (Nat.card (Level π 1) : ℝ) := by exact_mod_cast hm
  have hu : Tendsto (fun s => (spectralU π s)⁻¹) (comap Complex.re atTop) (𝓝 0) := by
    simpa only [spectralU,inv_inv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using! (tendsto_spectralVar hp).pow 2
  apply ((block_limit hq hu (Eventually.of_forall (spectralU_ne_zero π)) i j).const_mul
    (β^(n+i.val-j.val))).congr'
  have h : Tendsto Complex.re (comap Complex.re atTop) atTop := tendsto_comap
  filter_upwards [h.eventually (eventually_gt_atTop
    ((n : ℝ)*(n+1)/2-((n : ℝ)+1)/2))] with s hs
  have ha := sub_lt_iff_lt_add.mp hs
  rw [intertwiningMatrix_raw hl hv hp ht hω hsq hβ ha,rawMatrix_eq hq (spectralU_ne_zero π s)
    (by simpa only [spectralU,spectralVar,Complex.ofReal_natCast] using spectral_regular hm ha)]
  rfl

end RamifiedSiegelSeries.Local
