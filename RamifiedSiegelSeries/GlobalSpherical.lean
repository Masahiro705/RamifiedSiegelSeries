module

public import RamifiedSiegelSeries.GlobalPlucker
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence of the spherical Plücker series

We dominate the series over the oriented Plücker image by the series
over the entire coordinate lattice. This gives the nonoptimal but explicit
half-plane Re(s) > (2n)^n / 2 for a general positive definite metric.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Metric

variable {n : ℕ} {H : Matrix (Choice n) (Choice n) ℝ} {s : ℂ}

def summand (H : Matrix (Choice n) (Choice n) ℝ) (s : ℂ) (v : Vec n) : ℂ :=
  (height H v : ℂ)^(-s)

def eisenstein (H : Matrix (Choice n) (Choice n) ℝ) (s : ℂ) : ℂ :=
  ∑' v : oriented n, summand H s v.val

theorem choice_card (n : ℕ) : Fintype.card (Choice n) = (2*n)^n := by
  rw [Fintype.card_fun,Fintype.card_sum,Fintype.card_fin,two_mul]

def realVec (v : Vec n) : Choice n → ℝ := fun i => v i

theorem realVec_injective : Function.Injective (realVec (n := n)) := by
  intro v w h
  exact funext fun i => Int.cast_injective (congrFun h i)

@[simp] theorem realVec_zero : realVec (0 : Vec n) = 0 := by ext; simp [realVec]

theorem height_pos (hH : H.PosDef) {v : Vec n} (hv : v ≠ 0) : 0 < height H v := by
  have hx : realVec v ≠ 0 := fun he => hv (realVec_injective (he.trans realVec_zero.symm))
  simpa only [star_trivial] using! hH.dotProduct_mulVec_pos hx

theorem height_nonneg (hH : H.PosDef) (v : Vec n) : 0 ≤ height H v := by
  simpa only [star_trivial] using!
    hH.posSemidef.dotProduct_mulVec_nonneg (realVec v)

private theorem unit_mem {x : Choice n → ℝ} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ sphere (0 : Choice n → ℝ) 1 := by
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem height_lower_bound (hH : H.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Vec n, c * ‖realVec v‖^2 ≤ height H v := by
  let q : (Choice n → ℝ) → ℝ := fun x => x ⬝ᵥ H *ᵥ x
  have hq : Continuous q := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have : Nonempty (Choice n) := ⟨Sum.inr⟩
  obtain ⟨y,hy,hm⟩ := (isCompact_sphere (0 : Choice n → ℝ) 1).exists_isMinOn
    ⟨_,unit_mem (show (1 : Choice n → ℝ) ≠ 0 from one_ne_zero)⟩ hq.continuousOn
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  refine ⟨q y,by simpa [q,star_trivial] using hH.dotProduct_mulVec_pos hy0,?_⟩
  intro v
  change _ ≤ q (realVec v)
  by_cases hv : realVec v = 0
  · simp [hv,q]
  have h : q y ≤ q (‖realVec v‖⁻¹ • realVec v) := hm (unit_mem hv)
  unfold q at *
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  have hn := norm_pos_iff.mpr hv
  field_simp at h
  exact h

set_option maxHeartbeats 800000 in
theorem summable_lattice (r : ℝ) (hr : r < -(Fintype.card (Choice n) : ℝ)) :
    Summable (fun v : Vec n => ‖realVec v‖^r) := by
  let b := Pi.basisFun ℝ (Choice n)
  let L := Submodule.span ℤ (Set.range b)
  let f : Vec n → L := fun v => ⟨realVec v,by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    rw [Pi.basisFun_repr]
    exact ⟨v i,rfl⟩⟩
  have hi : Function.Injective f := fun _ _ h =>
    realVec_injective (congrArg Subtype.val h)
  have hr' : r < -(Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L,Module.finrank_fintype_fun_eq_card]
    exact hr
  have hs := (ZLattice.summable_norm_rpow L r hr').comp_injective hi
  simpa only [Function.comp_def,Submodule.norm_coe,f] using! hs

theorem summable_height (hH : H.PosDef) {a : ℝ}
    (ha : (Fintype.card (Choice n) : ℝ)/2 < a) :
    Summable (fun v : Vec n => height H v ^ (-a)) := by
  obtain ⟨c,hc,hb⟩ := height_lower_bound hH
  have ha' : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hs := summable_lattice (n := n) ((2:ℕ)*(-a)) (by push_cast; linarith)
  refine (hs.mul_left (c^(-a))).of_nonneg_of_le
    (fun v => Real.rpow_nonneg (height_nonneg hH v) _) ?_
  intro v
  rw [Real.rpow_natCast_mul (norm_nonneg _),← Real.mul_rpow hc.le (sq_nonneg _)]
  by_cases hv : realVec v = 0
  · change (realVec v ⬝ᵥ H *ᵥ realVec v) ^ (-a) ≤ _
    simp [hv]
  have := norm_pos_iff.mpr hv
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (hb v) (neg_nonpos.mpr ha'.le)

theorem norm_summand (hH : H.PosDef) (hs : 0 < s.re) (v : Vec n) :
    ‖summand H s v‖ = height H v ^ (-s.re) := by
  by_cases hv : v = 0
  · have hn : s ≠ 0 := by intro h; simp [h] at hs
    rw [summand,show height H v = 0 by simp [hv,height],Complex.ofReal_zero,
      Complex.zero_cpow (neg_ne_zero.mpr hn),norm_zero,Real.zero_rpow (neg_ne_zero.mpr hs.ne')]
  rw [summand,Complex.norm_cpow_eq_rpow_re_of_pos (height_pos hH hv),Complex.neg_re]

theorem summable_all (hH : H.PosDef) (hs : (Fintype.card (Choice n) : ℝ)/2 < s.re) :
    Summable (summand H s) :=
  Summable.of_norm_bounded (summable_height hH hs)
    (fun v => (norm_summand hH (lt_of_le_of_lt (by positivity) hs) v).le)

theorem summable (hH : H.PosDef) (hs : (Fintype.card (Choice n) : ℝ)/2 < s.re) :
    Summable (fun v : oriented n => summand H s v.val) :=
  (summable_all hH hs).subtype _

private theorem strip_majorant (hH : H.PosDef) {a b : ℝ}
    (ha : (Fintype.card (Choice n) : ℝ)/2 < a) (hb : a < b) :
    ∃ u : oriented n → ℝ, Summable u ∧
      ∀ (v : oriented n) (w : ℂ), a < w.re ∧ w.re < b → ‖summand H w v.val‖ ≤ u v := by
  have hs := (summable_height hH ha).add (summable_height hH (ha.trans hb))
  refine ⟨_,hs.subtype (fun v => v ∈ oriented n),?_⟩
  intro v w hw
  have hw0 : 0 < w.re := (lt_of_le_of_lt (by positivity) ha).trans hw.1
  rw [norm_summand hH hw0]
  change _ ≤ height H v.val ^ (-a) + height H v.val ^ (-b)
  rcases (height_nonneg hH v.val).eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (neg_ne_zero.mpr hw0.ne')]
    positivity
  rcases le_total 1 (height H v.val) with hx|hx
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le hx
      (neg_le_neg hw.1.le)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_ge h hx (neg_le_neg hw.2.le))


/-- Bounded weights, for instance from a quadratic character on a level
stratum. They may vanish outside the stratum. -/
def weighted (w : oriented n → ℂ) (H : Matrix (Choice n) (Choice n) ℝ) (s : ℂ) : ℂ :=
  ∑' v : oriented n, w v * summand H s v.val

theorem weighted_one (H : Matrix (Choice n) (Choice n) ℝ) :
    weighted (fun _ => 1) H = eisenstein H := by
  funext s
  simp [weighted,eisenstein]

theorem summable_weighted (w : oriented n → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1) (hH : H.PosDef)
    (hs : (Fintype.card (Choice n) : ℝ)/2 < s.re) :
    Summable (fun v : oriented n => w v * summand H s v.val) := by
  refine Summable.of_norm_bounded (summable hH hs).norm fun v => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw v)

private theorem strip_majorant_weighted (w : oriented n → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)
    (hH : H.PosDef) {a b : ℝ}
    (ha : (Fintype.card (Choice n) : ℝ)/2 < a) (hb : a < b) :
    ∃ u : oriented n → ℝ, Summable u ∧
      ∀ (v : oriented n) (s : ℂ), a < s.re ∧ s.re < b → ‖w v * summand H s v.val‖ ≤ u v := by
  obtain ⟨u,hu,h⟩ := strip_majorant hH ha hb
  refine ⟨u,hu,fun v s hs => ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw v)).trans (h v s hs)

/-- Uniform convergence on every vertical strip strictly to the right of
the stated abscissa, with no bound on the imaginary part. -/
theorem uniform_strip_weighted (w : oriented n → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)
    (hH : H.PosDef) {a b : ℝ}
    (ha : (Fintype.card (Choice n) : ℝ)/2 < a) (hb : a < b) :
    TendstoUniformlyOn
      (fun t : Finset (oriented n) => fun s => ∑ v ∈ t, w v * summand H s v.val)
      (weighted w H) Filter.atTop {s : ℂ | a < s.re ∧ s.re < b} := by
  obtain ⟨u,hu,hw'⟩ := strip_majorant_weighted w hw hH ha hb
  exact tendstoUniformlyOn_tsum (f := fun v : oriented n => fun s => w v * summand H s v.val) hu hw'

theorem differentiableOn_weighted (w : oriented n → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)
    (hH : H.PosDef) :
    DifferentiableOn ℂ (weighted w H) {s | (Fintype.card (Choice n) : ℝ)/2 < s.re} := by
  intro s hs
  obtain ⟨a,ha,has⟩ := exists_between (show (Fintype.card (Choice n) : ℝ)/2 < s.re from hs)
  obtain ⟨b,hb⟩ := exists_gt s.re
  obtain ⟨u,hu,hw'⟩ := strip_majorant_weighted w hw hH ha (has.trans hb)
  let U := {w : ℂ | a < w.re ∧ w.re < b}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hd : DifferentiableOn ℂ (weighted w H) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun v : oriented n => fun s => w v * summand H s v.val) hu ?_ hU hw'
    intro v
    refine (differentiable_const (w v)).differentiableOn.mul (differentiableOn_id.neg.const_cpow (.inr ?_))
    intro w h
    have hpos : 0 < w.re := (lt_of_le_of_lt (by positivity) ha).trans h.1
    exact neg_ne_zero.mpr (show w ≠ 0 by intro he; simp [he] at hpos)
  exact (hd.differentiableAt (hU.mem_nhds ⟨has,hb⟩)).differentiableWithinAt


theorem uniform_strip (hH : H.PosDef) {a b : ℝ}
    (ha : (Fintype.card (Choice n) : ℝ)/2 < a) (hb : a < b) :
    TendstoUniformlyOn
      (fun t : Finset (oriented n) => fun s => ∑ v ∈ t, summand H s v.val)
      (eisenstein H) Filter.atTop {s : ℂ | a < s.re ∧ s.re < b} := by
  simpa only [one_mul,weighted_one] using
    uniform_strip_weighted (fun _ => 1) (by simp) hH ha hb

theorem differentiableOn_eisenstein (hH : H.PosDef) :
    DifferentiableOn ℂ (eisenstein H) {s | (Fintype.card (Choice n) : ℝ)/2 < s.re} := by
  rw [← weighted_one]
  exact differentiableOn_weighted (fun _ => 1) (by simp) hH

end RamifiedSiegelSeries.Spherical
