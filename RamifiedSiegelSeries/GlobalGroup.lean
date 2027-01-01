module

public import RamifiedSiegelSeries.GlobalMetric
public import RamifiedSiegelSeries.GlobalSpherical
public import RamifiedSiegelSeries.GlobalPluckerCoset

/-!
# Spherical Siegel Eisenstein series on the real group

Ordered minors count each unoriented minor n! times. The oriented
lattice also counts both signs of the primitive volume element.
Both factors are removed before comparison with the parabolic sum.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Complex

variable {n : ℕ} (g : Sp n ℝ) {s : ℂ}

/-- Sharp right half-plane for the covolume-squared parameter in positive degree. -/
def domain (n : ℕ) := {s : ℂ | ((n : ℝ)+1)/2 < s.re}

def volSq (δ : Sp n ℤ) (g : Sp n ℝ) := (lower δ g * (lower δ g)ᵀ).det

theorem volSq_pos (δ : Sp n ℤ) : 0 < volSq δ g := by
  have h := height_pos (metric_pos g) (plucker_ne_zero δ)
  rw [metric_height] at h
  exact pos_of_mul_pos_right h (Nat.cast_nonneg _)

theorem metric_term (δ : Sp n ℤ) (s : ℂ) :
    (n.factorial:ℂ)^s * summand (metric g) s (plucker δ) = (volSq δ g : ℂ)^(-s) := by
  have hf : (0:ℝ) < n.factorial := by positivity
  have hfc : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [summand,metric_height,ofReal_mul,ofReal_mul_cpow hf.le,ofReal_natCast,
    ← mul_assoc,← cpow_add _ _ hfc,add_neg_cancel,cpow_zero,one_mul]
  rfl

theorem metric_orthogonal (k : Sp n ℝ) (hk : k.val*k.valᵀ = 1) :
    metric (g*k) = metric g := by
  have he : (tensor k.val)ᵀ = tensor k.valᵀ := by ext; rfl
  change tensor (g.val*k.val) * (tensor (g.val*k.val))ᵀ = _
  rw [tensor_mul,transpose_mul,he,Matrix.mul_assoc,← Matrix.mul_assoc (tensor k.val),
    ← tensor_mul,hk,tensor_one,Matrix.one_mul]
  rfl

def series (s : ℂ) := (n.factorial:ℂ)^s / 2 * eisenstein (metric g) s

theorem series_eq_cosets (hn : 0 < n) (hs : s ∈ domain n) :
    series g s = ∑' c : Coset n, (volSq c.out g : ℂ)^(-s) := by
  have he (v : Vec n) : summand (metric g) s (-v) = summand (metric g) s v := by
    have he' : (fun i => ((-v) i : ℝ)) = -(fun i => (v i : ℝ)) := by ext; simp
    simp only [summand,height,he',mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  rw [series,eisenstein,tsum_oriented hn _ he (summable (metric_pos g) hs),
    ← mul_assoc,div_mul_cancel₀ _ (by norm_num),← tsum_mul_left]
  exact tsum_congr fun c => metric_term g c.out s

theorem series_left (γ : Sp n ℤ) (s : ℂ) :
    series (realSp γ * g) s = series g s := by
  rw [series,series,eisenstein,eisenstein,← (moveEquiv γ).tsum_eq
    (fun v => summand (metric g) s v.val)]
  simp only [summand,metric_translate]

theorem series_right (k : Sp n ℝ) (hk : k.val*k.valᵀ = 1) (s : ℂ) :
    series (g*k) s = series g s := by rw [series,metric_orthogonal g k hk,series]

theorem series_diff : DifferentiableOn ℂ (series g) (domain n) := by
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  exact ((differentiable_id.const_cpow (.inl hf)).div_const _).differentiableOn.mul
    (differentiableOn_eisenstein (metric_pos g))

end RamifiedSiegelSeries.Spherical
