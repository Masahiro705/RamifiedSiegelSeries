module

public import RamifiedSiegelSeries.FourierExpansionWalk
public import RamifiedSiegelSeries.AtInfinityQuotient

/-!
# Normalized row-space expansion

In the frame recursion of §14 take B = q^(-(2m+1)/2). The renormalized
quantity D(r,a) = B^(n+r-a) R(r,a) satisfies the walk relation independently
of m. Its initial values are precisely a reversed row of W. Thus the
evolution at a = 0 gives the product WH without matrix inversion, including
the rectangular case m < n.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FourierExpansion
open AtInfinity Finset

variable {q : ℝ} {m n i t : ℕ}

private theorem norm_eq (hq : 1 < q) (m : ℕ) :
    (Real.sqrt q : ℂ)⁻¹ ^ (2*m+1) =
    (Real.sqrt q : ℂ)⁻¹ * ((q:ℂ)^m)⁻¹ := by
  rw [pow_succ', pow_mul, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (zero_lt_one.trans hq).le,
    inv_pow]

private theorem norm_sq (hq : 1 < q) (m : ℕ) :
    ((Real.sqrt q : ℂ)⁻¹ ^ (2*m+1))^2 * (q:ℂ)^(2*m) = 1/(q:ℂ) := by
  have hq0 := Full.nz hq
  rw [norm_eq hq, mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (zero_lt_one.trans hq).le,
    Nat.mul_comm 2 m, pow_mul]
  field_simp

private theorem flag (hq : 1 < q) (hi : i ≤ n) (ht : t ≤ n) :
    gaussian q (n-i) t / gaussian q n t = gaussian q (n-t) i / gaussian q n i := by
  by_cases h : i+t ≤ n
  · have := fac_ne hq i
    have := fac_ne hq t
    have := fac_ne hq n
    have := fac_ne hq (n-i)
    have := fac_ne hq (n-t)
    have := fac_ne hq (n-i-t)
    simp only [gaussian, ite_eq_left hi, ite_eq_left ht, ite_eq_left (show t ≤ n-i by omega),
      ite_eq_left (show i ≤ n-t by omega), show n-t-i = n-i-t by omega]
    field_simp
  · simp only [gaussian, ite_eq_right (show ¬ t ≤ n-i by omega),
      ite_eq_right (show ¬ i ≤ n-t by omega), zero_div]

theorem W_mul_H (hq : 1 < q) (i : Fin (min m n+1)) (r : Fin (n+1)) :
    (W q m n * H q n) i r =
    ∑ t ∈ range (r.val+1), walks q r.val t *
      (((Real.sqrt q : ℂ)⁻¹ ^ (2*m+1)) ^ (n-t) *
        (gaussian q (n-i.val) t / gaussian q n t)) := by
  rw [Matrix.mul_apply]
  have hs : range (r.val+1) ⊆ range (n+1) := range_mono (by omega)
  refine Eq.trans ?_ (sum_subset hs ?_).symm
  · apply sum_bij (fun j _ ↦ n-j.val)
    · exact fun j _ ↦ mem_range.mpr (by omega)
    · intro j _ k _ he
      apply Fin.ext
      omega
    · intro t ht
      have := mem_range.mp ht
      exact ⟨⟨n-t, by omega⟩, mem_univ _, by simp; omega⟩
    · intro j _
      rw [W_gaussian, H_walks hq, norm_eq hq, flag hq (by omega) (by omega),
        show n - (n-j.val) = j.val by omega, mul_comm]
  · intro a _ ha
    exact mul_eq_zero_of_left (walks_zero (by have := mt mem_range.mpr ha; omega)) _

private theorem normalized_step (hq : 1 < q)
    (R : ℕ → ℕ → ℂ)
    (hrec : ∀ r a, r+a < n → R (r+1) a =
      ((q:ℂ)^(2*m)/(q:ℂ)^a) * R r (a+1) + (1-1/(q:ℂ)^a) * R r (a-1)) :
    let D := fun r a ↦ ((Real.sqrt q : ℂ)⁻¹ ^ (2*m+1)) ^ (n+r-a) * R r a
    ∀ r a, r+a < n → D (r+1) a =
      D r (a+1)/(q:ℂ)^(a+1) + (1-1/(q:ℂ)^a) * D r (a-1) := by
  intro D r a h
  dsimp only [D]
  rw [hrec r a h, mul_add]
  congr 1
  · rw [show n+(r+1)-a = (n+r-(a+1)) + 2 by omega, pow_add, pow_succ (q:ℂ)]
    have hq0 := Full.nz hq
    have hs := norm_sq hq m
    generalize ((Real.sqrt q : ℂ)⁻¹ ^ (2*m+1)) = B at *
    calc
      _ = B ^ (n+r-(a+1)) * (B^2 * (q:ℂ)^(2*m)) * R r (a+1) / (q:ℂ)^a := by ring
      _ = _ := by rw [hs]; ring
  · by_cases ha : a = 0
    · simp [ha]
    · rw [show n+(r+1)-a = n+r-(a-1) by omega, mul_left_comm]

/-- The row-space expansion, with only the frame recursion and its initial
row as inputs. There is no lower bound on m. -/
theorem expand (hq : 1 < q) (i : Fin (min m n + 1)) (r : Fin (n+1))
    (R : ℕ → ℕ → ℂ)
    (h₀ : ∀ a, a ≤ n → R 0 a = gaussian q (n-i.val) a / gaussian q n a)
    (hrec : ∀ r a, r+a < n → R (r+1) a =
      ((q:ℂ)^(2*m)/(q:ℂ)^a)*R r (a+1) + (1-1/(q:ℂ)^a)*R r (a-1)) :
    ((Real.sqrt q : ℂ)⁻¹ ^ (2*m+1)) ^ (n+r.val) * R r.val 0 = (W q m n * H q n) i r := by
  have h := walks_expansion (n := n) hq
    (fun r a ↦ ((Real.sqrt q : ℂ)⁻¹ ^ (2*m+1)) ^ (n+r-a) * R r a)
    (normalized_step hq R hrec) r.val 0 (by omega)
  simp only [Nat.add_zero, Nat.sub_zero] at h
  rw [h, W_mul_H hq]
  apply sum_congr rfl
  intro t ht
  rw [h₀ t (by have := mem_range.mp ht; omega)]

end RamifiedSiegelSeries.FourierExpansion
