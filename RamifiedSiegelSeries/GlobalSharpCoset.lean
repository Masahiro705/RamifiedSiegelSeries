module

public import RamifiedSiegelSeries.GlobalGroup
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Summability on cosets and oriented tuples

The argument is independent of the parameter. Both orientations contribute
the same term, and the ordered-minor normalization is a nonzero scalar.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical

variable {n : ℕ}

private theorem summable_twice {ι : Type} (f : ι → ℂ) :
    (Summable fun x : ι × Bool => f x.1) ↔ Summable f := by
  constructor
  · intro hs
    exact hs.comp_injective (show Function.Injective (fun i : ι => (i,false)) from
      fun i j h => congrArg Prod.fst h)
  · intro hs
    have h1 : Summable (fun _ : Bool => (1:ℂ)) := (hasSum_fintype _).summable
    simpa only [mul_one] using summable_mul_of_summable_norm hs.norm h1.norm

theorem summable_cosets_iff_oriented (hn : 0 < n) (g : Sp n ℝ) (s : ℂ) :
    (Summable fun c : Coset n => (volSq c.out g : ℂ)^(-s)) ↔
    Summable (fun v : oriented n => summand (metric g) s v.val) := by
  have hf : (n.factorial:ℂ)^s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr n.factorial_ne_zero))
  have he (v : Vec n) : summand (metric g) s (-v) = summand (metric g) s v := by
    have he' : (fun i => ((-v) i : ℝ)) = -(fun i => (v i : ℝ)) := by ext; simp
    simp only [summand,height,he',Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  have eq : (fun x : Coset n × Bool => (n.factorial:ℂ)^s *
      summand (metric g) s ((signedCosetEquiv hn) x).val) =
      fun x : Coset n × Bool => (volSq x.1.out g : ℂ)^(-s) := by
    funext x
    change _ * summand _ _ (if x.2 then -plucker x.1.out else plucker x.1.out) = _
    split <;> simp only [he, metric_term]
  rw [← (signedCosetEquiv hn).summable_iff]
  conv => rhs; rw [← summable_mul_left_iff hf]
  simp only [Function.comp_apply,eq]
  exact (summable_twice (fun c : Coset n => (volSq c.out g : ℂ)^(-s))).symm

end RamifiedSiegelSeries.Spherical
