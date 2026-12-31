module

public import RamifiedSiegelSeries.GlobalHeckePivotRow

/-!
# Finite symmetric sums for the U(p) cusp calculation

A split one-dimensional summand of norm x contributes χ(x)Y if nondegenerate
and one otherwise. Congruence invariance and this rule determine the entire
sum by a second-order recurrence. The singular stratum with nonzero border
contributes the hyperbolic factor χ(−1)Y².
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem sum_border {m : ℕ} (f : Sym (m+1) K → ℂ) :
    ∑ S, f S = ∑ x : K, ∑ y : Fin m → K, ∑ T : Sym m K, f (border x y T) := by
  rw [← Equiv.sum_comp (borderEquiv K m) f]
  simp only [Fintype.sum_prod_type]
  rfl

variable (h2 : (2:K) ≠ 0) (χ : K → ℂ) (h0 : χ 0 = 0)
    (hm : ∀ x y, χ (x*y) = χ x * χ y) (hs : ∀ x : K, x ≠ 0 → χ x ^ 2 = 1)
    (Y : ℂ) (W : (n:ℕ) → Sym n K → ℂ)
    (hi : ∀ n (g : Matrix (Fin n) (Fin n) K), IsUnit g → ∀ T, W n (congruence g T) = W n T)
    (hb : ∀ n x T, W (n+1) (border x 0 T) = (if x = 0 then 1 else χ x * Y) * W n T)

include hi hb in
theorem pivot_nonzero {m : ℕ} {x : K} (hx : x ≠ 0) (y : Fin m → K) :
    ∑ S, W (m+1) (border x y S) = χ x * Y * ∑ T, W m T := by
  let u := fun i => -y i / x
  have hu := Elim.shear_unit (show (Fin.cons (0:K) u : Fin (m+1) → K) 0 = 0 from rfl)
  have he : (fun i => y i + u i * x) = 0 := by
    funext i
    simp [u,div_mul_cancel₀ _ hx]
  rw [← Equiv.sum_comp (shearTailEquiv x y u) (W m),Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← hi _ _ hu,border_shear,he,hb,ite_eq_right hx]
  rfl

include h2 hm hs hi hb in
omit [Fintype K] in
theorem pivot_pair {n : ℕ} {t : K} (ht : t ≠ 0) (d : K) (z : Fin n → K) (S : Sym n K) :
    W (n+2) (border 0 (Fin.cons t 0) (border d z S)) = χ (-1) * Y^2 * W n S := by
  obtain ⟨g,hg,eg⟩ := split_partner h2 ht d z S
  obtain ⟨h,hh,eh⟩ := split_hyperbolic t S
  have h1 : χ 1 = 1 := by
    simpa only [← hm,one_mul,sq] using hs 1 one_ne_zero
  have e : χ (-(t^2)) = χ (-1) := by
    rw [← neg_one_mul,hm,sq,hm,← sq,hs t ht,mul_one]
  rw [← hi _ _ hg,eg,← hi _ _ hh,eh,hb,hb,ite_eq_right (neg_ne_zero.mpr (pow_ne_zero 2 ht)),
    ite_eq_right one_ne_zero,e,h1]
  ring

include h2 hm hs hi hb in
theorem pivot_singular {n : ℕ} {y : Fin (n+1) → K} (hy : y ≠ 0) :
    ∑ T, W (n+2) (border 0 y T) =
      (Fintype.card K : ℂ)^(n+1) * χ (-1) * Y^2 * ∑ T, W n T := by
  obtain ⟨g,t,hg,ht,hgy⟩ := move_border hy
  let e := Equiv.ofBijective (congruence g) ⟨congruence_injective hg,
    Finite.surjective_of_injective (congruence_injective hg)⟩
  calc
    _ = ∑ T, W (n+2) (border 0 (Fin.cons t 0) T) := by
      refine Fintype.sum_equiv e _ _ fun T => ?_
      rw [← hi _ _ (corner_one _ hg),corner_congruence,hgy]
      rfl
    _ = _ := by
      rw [sum_border]
      simp_rw [pivot_pair h2 χ hm hs Y W hi hb ht]
      simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,pow_succ]
      ring

include h2 hm hs hi hb in
theorem pivot_zero (n : ℕ) :
    ∑ y : Fin (n+1) → K, ∑ T, W (n+2) (border 0 y T) =
      (∑ T, W (n+1) T) + ((Fintype.card K : ℂ)^(n+1)-1) *
        (Fintype.card K : ℂ)^(n+1) * χ (-1) * Y^2 * ∑ T, W n T := by
  let B := (Fintype.card K : ℂ)^(n+1) * χ (-1) * Y^2 * ∑ T, W n T
  calc
    _ = ∑ y : Fin (n+1) → K, ((if y = 0 then (∑ T, W (n+1) T) - B else 0) + B) := by
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y = 0
      · subst y
        simp [hb]
      · rw [ite_eq_right hy,zero_add]
        exact pivot_singular h2 χ hm hs Y W hi hb hy
    _ = _ := by
      rw [sum_add_distrib]
      simp [B]
      ring

include h2 h0 hm hs hi hb in
/-- Recurrence for all dimensions. Both the trivial character extended by
zero and the quadratic character satisfy the three character hypotheses. -/
theorem sum_pivot (n : ℕ) :
    let q : ℂ := Fintype.card K
    (∑ T, W (n+2) T) = (1 + q^(n+1) * (∑ x, χ x) * Y) * (∑ T, W (n+1) T)
      + (q^(n+1)-1) * q^(n+1) * χ (-1) * Y^2 * ∑ T, W n T := by
  let q : ℂ := Fintype.card K
  let A := ∑ y : Fin (n+1) → K, ∑ T, W (n+2) (border 0 y T)
  calc
    _ = ∑ x, ((if x = 0 then A else 0) + q^(n+1) * χ x * Y * ∑ T, W (n+1) T) := by
      rw [sum_border]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0
      · subst x
        simp [h0,A]
      rw [ite_eq_right hx,zero_add]
      simp_rw [pivot_nonzero χ Y W hi hb hx]
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      unfold q
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),← sum_mul,← sum_mul,← Finset.mul_sum]
      unfold A q
      rw [pivot_zero h2 χ hm hs Y W hi hb]
      ring

end RamifiedSiegelSeries.GlobalHecke
