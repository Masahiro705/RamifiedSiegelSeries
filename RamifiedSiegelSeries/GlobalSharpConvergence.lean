module

public import RamifiedSiegelSeries.GlobalSharpMatrix
public import RamifiedSiegelSeries.GlobalSharpCoset
public import RamifiedSiegelSeries.GlobalSharpLower
public import RamifiedSiegelSeries.GlobalSharpUpper

/-!
# Exact abscissae of the global Siegel series

All sums below are unordered. For complex terms this is equivalent to
absolute summability. The classical exponent is twice the exponent on
the square of the covolume. We include degree zero separately.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
variable {n : ℕ} {H : Matrix (Choice n) (Choice n) ℝ}

theorem sharp_height_iff (hn : 0 < n) (hH : H.PosDef) (a : ℝ) :
    (Summable fun v : oriented n => height H v.val ^ (-a)) ↔ ((n:ℝ)+1)/2 < a :=
  ⟨sharp_necessary hn hH,sharp_sufficient hH⟩

theorem sharp_oriented_iff (hn : 0 < n) (hH : H.PosDef) (s : ℂ) :
    (Summable fun v : oriented n => summand H s v.val) ↔ ((n:ℝ)+1)/2 < s.re := by
  have he (v : oriented n) : ‖summand H s v.val‖ = height H v.val ^ (-s.re) := by
    obtain ⟨_,g,rfl⟩ := v
    rw [summand,Complex.norm_cpow_eq_rpow_re_of_pos (height_pos hH (plucker_ne_zero g)),
      Complex.neg_re]
  rw [← summable_norm_iff]
  simp only [he,sharp_height_iff hn hH]

/-- Necessary and sufficient condition in the global group convention. -/
theorem sharp_cosets_iff (hn : 0 < n) (g : Sp n ℝ) (s : ℂ) :
    (Summable fun c : Coset n => (volSq c.out g : ℂ)^(-s)) ↔ ((n:ℝ)+1)/2 < s.re := by
  rw [summable_cosets_iff_oriented hn,sharp_oriented_iff hn (metric_pos _)]

theorem sharp_cosets_absolute_iff (hn : 0 < n) (g : Sp n ℝ) (s : ℂ) :
    (Summable fun c : Coset n => ‖(volSq c.out g : ℂ)^(-s)‖) ↔ ((n:ℝ)+1)/2 < s.re :=
  summable_norm_iff.trans (sharp_cosets_iff hn g s)

/-- The public domain is exactly where the defining coset series has the
declared value. This statement makes no use of a value for divergent sums. -/
theorem series_hasSum_iff (hn : 0 < n) (g : Sp n ℝ) (s : ℂ) :
    HasSum (fun c : Coset n => (volSq c.out g : ℂ)^(-s)) (series g s) ↔ s ∈ domain n := by
  constructor
  · exact fun hs => (sharp_cosets_iff hn g s).mp hs.summable
  · intro hs
    rw [series_eq_cosets g hn hs]
    exact ((sharp_cosets_iff hn g s).mpr hs).hasSum

namespace SiegelPoint
variable (z : SiegelPoint n)

/-- The sum of |det(CZ+D)|^(-s) over primitive symmetric pairs modulo GL(n,ℤ). -/
theorem sharp_matrix_iff (hn : 0 < n) (s : ℂ) :
    Summable (z.matrixTerm s) ↔ (n:ℝ)+1 < s.re := by
  rw [z.summable_matrix_iff,sharp_cosets_iff hn,Complex.div_ofNat_re]
  constructor <;> intro h <;> linarith

/-- Absolute convergence expressed without complex powers. -/
theorem sharp_matrix_absolute_iff (hn : 0 < n) (s : ℂ) :
    (Summable fun p => z.matrixDenominator p ^ (-s.re)) ↔ (n:ℝ)+1 < s.re :=
  (z.absolute_matrix_iff s).trans (z.sharp_matrix_iff hn s)

theorem sharp_matrix_real_iff (hn : 0 < n) (σ : ℝ) :
    (Summable fun p => z.matrixDenominator p ^ (-σ)) ↔ (n:ℝ)+1 < σ :=
  z.sharp_matrix_absolute_iff hn σ

theorem matrix_boundary (hn : 0 < n) :
    ¬ Summable (fun p => z.matrixDenominator p ^ (-((n:ℝ)+1))) :=
  fun h => lt_irrefl _ ((z.sharp_matrix_real_iff hn _).mp h)

theorem matrix_all_degrees (s : ℂ) :
    Summable (z.matrixTerm s) ↔ n = 0 ∨ (n:ℝ)+1 < s.re := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [z.summable_matrix_iff]
    have : Subsingleton (Sp 0 ℤ) := ⟨fun g h => Subtype.ext (by ext i; exact isEmptyElim i)⟩
    have : Finite (Coset 0) := Finite.of_surjective _ (Quotient.mk_surjective (s :=
      QuotientGroup.rightRel (siegelParabolic 0)))
    let := Fintype.ofFinite (Coset 0)
    exact iff_of_true (hasSum_fintype _).summable (Or.inl rfl)
  · simp [hn.ne',z.sharp_matrix_iff hn]

end SiegelPoint
end RamifiedSiegelSeries.Spherical
