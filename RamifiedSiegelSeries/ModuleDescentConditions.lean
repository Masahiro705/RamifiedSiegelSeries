module

public import RamifiedSiegelSeries.ModuleBasic
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

/-!
# From vanishing at signed powers to polynomial divisibility

The two variables are kept separate. First specialize the series variable
to `x`, then use a polynomial in the rank marker for the divisibility test.
-/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule
open Polynomial Finset

/-- The polynomial in the rank marker after specializing the series variable. -/
def rankAt (n : ℕ) (v : Row) (x : ℂ) : ℂ[X] :=
  ∑ t : Fin (n+1), C ((v t.val).eval x) * X^(n-t.val)

/-- The factor of degree `2*r` in the rank marker, with `ε = χ(-1)`. -/
def rankFactor (q ε : ℂ) (r : ℕ) : ℂ[X] :=
  ∏ a ∈ range r, (X^2 - C (ε * q^(2*a+1)))

/-- Both signs of the exceptional parameter have the same required factor. -/
def Divisible (q ε : ℂ) (n : ℕ) (v : Row) : Prop :=
  ∀ r : ℕ, 0 < r → 2*r < n →
    rankFactor q ε r ∣ rankAt n v ((q^r)⁻¹) ∧
    rankFactor q ε r ∣ rankAt n v (-(q^r)⁻¹)

variable {q G : ℂ}

private theorem signed_dvd {p : ℂ[X]} {a : ℂ} (ha : a ≠ 0)
    (hp : ∀ y : ℂ, y^2 = a^2 → p.eval y = 0) : X^2 - C (a^2) ∣ p := by
  have hd : a ≠ -a := fun he => ha (CharZero.neg_eq_self_iff.mp he.symm)
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hd).isUnit
  have h1 : X - C a ∣ p := dvd_iff_isRoot.mpr (hp _ rfl)
  have h2 : X - C (-a) ∣ p := dvd_iff_isRoot.mpr (hp _ (neg_sq a))
  rw [show X^2 - C (a^2) = (X - C a) * (X - C (-a)) by rw [map_pow,map_neg]; ring]
  exact hcop.mul_dvd h1 h2

private theorem grid_dvd (hq : Function.Injective (fun i : ℕ => q^i))
    (hq0 : q ≠ 0) (hg : G ≠ 0) {r : ℕ} {p : ℂ[X]} :
    (∏ a ∈ range r, (X^2 - C (G^2 * q^(2*a)))) ∣ p ↔
      ∀ a < r, ∀ y : ℂ, y^2 = G^2 * q^(2*a) → p.eval y = 0 := by
  constructor
  · rintro ⟨b,hb⟩ a ha y hy
    rw [hb,eval_mul,eval_prod,prod_eq_zero (mem_range.mpr ha) (by
      rw [eval_sub,eval_pow,eval_X,eval_C,hy,sub_self]),zero_mul]
  · induction r with
    | zero => simp
    | succ r ih =>
      intro h
      obtain ⟨b,hb⟩ := ih (fun a ha => h a (by omega))
      rw [prod_range_succ,hb]
      apply mul_dvd_mul_left
      have esq : (G * q^r)^2 = G^2 * q^(2*r) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm r]
      rw [← esq]
      apply signed_dvd (mul_ne_zero hg (pow_ne_zero _ hq0))
      intro y hy
      have hy' := hy.trans esq
      have he := h r (Nat.lt_succ_self r) y hy'
      rw [hb,eval_mul,eval_prod] at he
      refine (mul_eq_zero.mp he).resolve_left (prod_ne_zero_iff.mpr ?_)
      intro a ha
      rw [eval_sub,eval_pow,eval_X,eval_C,hy']
      apply sub_ne_zero.mpr
      intro hh
      have heq := hq (mul_left_cancel₀ (pow_ne_zero 2 hg) hh)
      have ha' := mem_range.mp ha
      omega

theorem vanish_iff_dvd (q G : ℂ) (hq : Function.Injective (fun i : ℕ => q^i))
    (hq0 : q ≠ 0) (hg : G ≠ 0) (n : ℕ) (v : Row) :
    Vanish q G n v ↔ ∀ r : ℕ, 0 < r → 2*r < n → ∀ x : ℂ, q^(2*r)*x^2=1 →
      (∏ a ∈ range r, (X^2 - C (G^2*q^(2*a)))) ∣ rankAt n v x := by
  constructor
  · intro h r hr hn x hx
    apply (grid_dvd hq hq0 hg).mpr
    intro a ha y hy
    simpa only [rankAt,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using
      h r a hr hn ha x y hx hy
  · intro h r a hr hn ha x y hx hy
    simpa only [rankAt,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using
      (grid_dvd hq hq0 hg).mp (h r hr hn x hx) a ha y hy

/-- The root test used for descent is equivalent to the divisibility
condition with no Gauss sums left in its statement. -/
theorem vanish_iff_divisible (q G ε : ℂ) (hq : Function.Injective (fun i : ℕ => q^i))
    (hq0 : q ≠ 0) (hg : G ≠ 0) (hG : G^2 = ε*q) (n : ℕ) (v : Row) :
    Vanish q G n v ↔ Divisible q ε n v := by
  have hfactor (r : ℕ) : (∏ a ∈ range r, (X^2 - C (G^2 * q^(2*a)))) =
      rankFactor q ε r := by
    refine prod_congr rfl fun a _ => ?_
    rw [hG, pow_succ' q, mul_assoc]
  have hxy (r : ℕ) : q^(2*r)*((q^r)⁻¹)^2 = 1 := by
    rw [Nat.mul_comm 2,pow_mul,← mul_pow,mul_inv_cancel₀ (pow_ne_zero _ hq0),one_pow]
  rw [vanish_iff_dvd q G hq hq0 hg]
  simp only [hfactor]
  constructor
  · exact fun h r hr hn => ⟨h r hr hn _ (hxy r),h r hr hn _ (by rw [neg_sq,hxy])⟩
  · intro h r hr hn x hx
    have he : x^2 = ((q^r)⁻¹)^2 :=
      mul_left_cancel₀ (pow_ne_zero _ hq0) (hx.trans (hxy r).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl|rfl
    · exact (h r hr hn).1
    · exact (h r hr hn).2

/-- Truncate the zero-padded realization to the standard-section tuple. -/
def coordinates (n : ℕ) : Row →ₗ[ℂ[X]] (Fin (n+1) → ℂ[X]) where
  toFun v i := v i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The series variable belongs to the coefficient ring `ℂ[X]`. The outer
polynomial variable is the rank marker. -/
def encode (n : ℕ) : Row →ₗ[ℂ[X]] Polynomial ℂ[X] where
  toFun v := ∑ t : Fin (n+1), C (v t.val) * X^(n-t.val)
  map_add' u v := by simp only [Pi.add_apply,map_add,add_mul,sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,smul_eq_C_mul,mul_sum,mul_assoc]

theorem encode_deg (n : ℕ) (v : Row) : (encode n v).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem encode_coeff (n : ℕ) (v : Row) (d : ℕ) (hd : d ≤ n) :
    (encode n v).coeff d = v (n-d) := by
  change (∑ t : Fin (n+1), C (v t.val) * X^(n-t.val)).coeff d = _
  rw [finsetSum_coeff, sum_eq_single_of_mem (⟨n-d,by omega⟩ : Fin (n+1)) (mem_univ _)]
  · simp [Nat.sub_sub_self hd]
  · intro b _ hb
    have h : d ≠ n-b.val := by
      intro he
      apply hb
      apply Fin.ext
      simp [he, Nat.sub_sub_self (Nat.le_of_lt_succ b.isLt)]
    rw [coeff_C_mul_X_pow, ite_eq_right h]

theorem encode_map_eval (n : ℕ) (v : Row) (x : ℂ) :
    (encode n v).map (evalRingHom x) = rankAt n v x := by
  change (∑ t : Fin (n+1), C (v t.val) * X^(n-t.val)).map _ = _
  simp only [rankAt,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X]
  rfl

/-- The two conditions of the module theorem on a bivariate polynomial. -/
def Criterion (q ε : ℂ) (n : ℕ) (P : Polynomial ℂ[X]) : Prop :=
  P.natDegree ≤ n ∧ (∀ d ≤ n, X^d ∣ P.coeff d) ∧
  ∀ r : ℕ, 0 < r → 2*r < n →
    rankFactor q ε r ∣ P.map (evalRingHom ((q^r)⁻¹)) ∧
    rankFactor q ε r ∣ P.map (evalRingHom (-(q^r)⁻¹))

theorem criterion_encode_iff (q ε : ℂ) (n : ℕ) (v : Row) :
    Criterion q ε n (encode n v) ↔ Low n v ∧ Divisible q ε n v := by
  simp only [Criterion,encode_deg,true_and,encode_map_eval,Divisible]
  apply and_congr_left
  intro _
  constructor
  · intro h i
    by_cases hi : i ≤ n
    · have hi' := h (n-i) (Nat.sub_le n i)
      rwa [encode_coeff _ _ _ (Nat.sub_le n i),Nat.sub_sub_self hi] at hi'
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ i),pow_zero]
    exact one_dvd _
  · intro h d hd
    rw [encode_coeff _ _ _ hd]
    simpa only [Nat.sub_sub_self hd] using h (n-d)

private def ofPoly (n : ℕ) (P : Polynomial ℂ[X]) : Row :=
  fun i => if i ≤ n then P.coeff (n-i) else 0

private theorem encode_ofPoly {n : ℕ} {P : Polynomial ℂ[X]} (h : P.natDegree ≤ n) :
    encode n (ofPoly n P) = P := by
  ext d
  by_cases hd : d ≤ n
  · rw [encode_coeff _ _ _ hd]
    simp [ofPoly, Nat.sub_sub_self hd]
  · rw [natDegree_le_iff_coeff_eq_zero.mp (encode_deg n _) d (by omega),
      natDegree_le_iff_coeff_eq_zero.mp h d (by omega)]

/-- Translate the sequence module identity into literal finite-rank
polynomials with coefficients in the uncentered series variable. -/
theorem polynomial_span_iff (q G ε : ℂ) (hq : Function.Injective (fun i : ℕ => q^i))
    (hq0 : q ≠ 0) (hg : G ≠ 0) (hG : G^2 = ε*q) (n : ℕ) (s : Set Row)
    (h : ∀ v, v ∈ Submodule.span ℂ[X] s ↔ Supported n v ∧ Low n v ∧ Vanish q G n v)
    (P : Polynomial ℂ[X]) :
    P ∈ Submodule.span ℂ[X] (encode n '' s) ↔ Criterion q ε n P := by
  rw [← Submodule.map_span, Submodule.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [h,vanish_iff_divisible q G ε hq hq0 hg hG] at hv
    exact (criterion_encode_iff _ _ _ _).mpr hv.2
  · intro hp
    have he := encode_ofPoly hp.1
    refine ⟨ofPoly n P,?_,he⟩
    rw [h,vanish_iff_divisible q G ε hq hq0 hg hG,← criterion_encode_iff,he]
    exact ⟨fun i hi => ite_eq_right (not_le.mpr hi),hp⟩

/-- The same criterion for tuples without the extra zero coordinates. -/
theorem tuple_span_iff (q G ε : ℂ) (hq : Function.Injective (fun i : ℕ => q^i))
    (hq0 : q ≠ 0) (hg : G ≠ 0) (hG : G^2 = ε*q) (n : ℕ) (s : Set Row)
    (h : ∀ v, v ∈ Submodule.span ℂ[X] s ↔ Supported n v ∧ Low n v ∧ Vanish q G n v)
    (u : Fin (n+1) → ℂ[X]) :
    u ∈ Submodule.span ℂ[X] (coordinates n '' s) ↔
      Criterion q ε n (∑ i : Fin (n+1), C (u i) * X^(n-i.val)) := by
  rw [← Submodule.map_span, Submodule.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [h,vanish_iff_divisible q G ε hq hq0 hg hG] at hv
    exact (criterion_encode_iff _ _ n v).mpr hv.2
  · intro hp
    let v : Row := fun i => if hi : i < n+1 then u ⟨i,hi⟩ else 0
    have hcv : coordinates n v = u := by
      funext i
      change v i.val = _
      simp only [v,dite_eq_left i.isLt]
    rw [← hcv] at hp
    refine ⟨v,?_,hcv⟩
    rw [h,vanish_iff_divisible q G ε hq hq0 hg hG,← criterion_encode_iff]
    exact ⟨fun i hi => dite_eq_right (by omega : ¬ i < n+1),hp⟩

end RamifiedSiegelSeries.Local.SiegelModule
