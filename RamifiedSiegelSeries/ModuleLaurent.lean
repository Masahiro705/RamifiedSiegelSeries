module

public import RamifiedSiegelSeries.ModuleDescentConditions
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Laurent coefficients for the ramified Siegel module

Clearing denominators with one common power of the series variable gives
a tuple satisfying the orders at the origin. The signed specialization
conditions survive this operation, and the common power is a unit in the
Laurent polynomial ring.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule
open Polynomial Finset
open LaurentPolynomial (T)

/-- The original rows embedded in the finite tuple module over the Laurent ring. -/
def laurentCoordinates (n : ℕ) (v : Row) (i : Fin (n+1)) : LaurentPolynomial ℂ :=
  toLaurent (v i.val)

/-- Specialize the Laurent coefficients, keeping the rank marker as variable. -/
def laurentRankAt (n : ℕ) (u : Fin (n+1) → LaurentPolynomial ℂ) (x : ℂˣ) : ℂ[X] :=
  ∑ t : Fin (n+1), C (LaurentPolynomial.eval₂ (RingHom.id ℂ) x (u t)) * X^(n-t.val)

/-- The rank-marker divisibilities at the signed exceptional parameters. -/
def LaurentCriterion (q ε : ℂ) (n : ℕ) (u : Fin (n+1) → LaurentPolynomial ℂ) : Prop :=
  ∀ r : ℕ, 0 < r → 2*r < n → ∀ x : ℂˣ,
    (x : ℂ) = (q^r)⁻¹ ∨ (x : ℂ) = -(q^r)⁻¹ → rankFactor q ε r ∣ laurentRankAt n u x

variable {q ε : ℂ} {n : ℕ} {u v : Fin (n+1) → LaurentPolynomial ℂ}

theorem laurentRankAt_coordinates (n : ℕ) (w : Row) (x : ℂˣ) :
    laurentRankAt n (laurentCoordinates n w) x = rankAt n w x := by
  simp only [laurentRankAt, laurentCoordinates, LaurentPolynomial.eval₂_toLaurent, rankAt]
  rfl

theorem laurentCriterion_coordinates_iff (hq0 : q ≠ 0) (w : Row) :
    LaurentCriterion q ε n (laurentCoordinates n w) ↔ Divisible q ε n w := by
  simp only [LaurentCriterion,laurentRankAt_coordinates,Divisible]
  constructor
  · intro h r hr hn
    have hne := inv_ne_zero (pow_ne_zero r hq0)
    exact ⟨h r hr hn (Units.mk0 _ hne) (Or.inl rfl),
      h r hr hn (Units.mk0 _ (neg_ne_zero.mpr hne)) (Or.inr rfl)⟩
  · intro h r hr hn x hx
    rcases hx with hx|hx
    · rw [hx]
      exact (h r hr hn).1
    · rw [hx]
      exact (h r hr hn).2

theorem LaurentCriterion.smul (hu : LaurentCriterion q ε n u) (a : LaurentPolynomial ℂ) :
    LaurentCriterion q ε n (a • u) := by
  intro r hr hn x hx
  have he : laurentRankAt n (a • u) x =
      C (LaurentPolynomial.eval₂ (RingHom.id ℂ) x a) * laurentRankAt n u x := by
    simp only [laurentRankAt,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum,mul_assoc]
  rw [he]
  exact dvd_mul_of_dvd_right (hu r hr hn x hx) _

theorem LaurentCriterion.add (hu : LaurentCriterion q ε n u) (hv : LaurentCriterion q ε n v) :
    LaurentCriterion q ε n (u + v) := by
  intro r hr hn x hx
  have he : laurentRankAt n (u + v) x = laurentRankAt n u x + laurentRankAt n v x := by
    simp only [laurentRankAt,Pi.add_apply,map_add,add_mul,sum_add_distrib]
  rw [he]
  exact dvd_add (hu r hr hn x hx) (hv r hr hn x hx)

private theorem clear_laurent_tuple (u : Fin (n+1) → LaurentPolynomial ℂ) :
    ∃ (k : ℕ) (w : Row), Supported n w ∧ Low n w ∧
      laurentCoordinates n w = (T (k : ℤ) : LaurentPolynomial ℂ) • u := by
  choose d p hp using fun i => LaurentPolynomial.exists_T_pow (u i)
  let k : ℕ := (univ.sup d) + n
  have hk (i : Fin (n+1)) : d i + n ≤ k :=
    Nat.add_le_add_right (le_sup (f := d) (mem_univ i)) _
  let w : Row := fun j => if hj : j < n+1 then
    p ⟨j,hj⟩ * X^(k - d ⟨j,hj⟩) else 0
  refine ⟨k, w, fun i hi => dite_eq_right (by omega : ¬ i < n+1),?_,?_⟩
  · intro i
    by_cases hi : i < n+1
    · simp only [w,dite_eq_left hi]
      have hki := hk ⟨i,hi⟩
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    · simp only [w,dite_eq_right hi,dvd_zero]
  · funext i
    have hki := hk i
    simp only [laurentCoordinates,w,dite_eq_left i.isLt,Pi.smul_apply,smul_eq_mul,
      map_mul,toLaurent_X_pow,hp]
    rw [LaurentPolynomial.mul_T_assoc, show (d i : ℤ) + ↑(k-d i) = (k : ℤ) by omega,
      mul_comm]

private theorem laurentCoordinates_mem {s : Set Row} {w : Row}
    (hw : w ∈ Submodule.span ℂ[X] s) :
    laurentCoordinates n w ∈ Submodule.span (LaurentPolynomial ℂ) (laurentCoordinates n '' s) := by
  induction hw using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span ⟨a,ha,rfl⟩
  | zero =>
    rw [show laurentCoordinates n 0 = 0 by funext i; simp [laurentCoordinates]]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [show laurentCoordinates n (a+b) = laurentCoordinates n a + laurentCoordinates n b by
      funext i; simp [laurentCoordinates]]
    exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    rw [show laurentCoordinates n (a • b) = toLaurent a • laurentCoordinates n b by
      funext i; simp [laurentCoordinates]]
    exact Submodule.smul_mem _ _ hb

/-- Over the Laurent polynomial ring the exceptional divisibilities alone
characterize the span. The common scalar used to clear the denominators is
independent of the coordinate. -/
theorem laurent_span_iff (q G ε : ℂ) (hq : Function.Injective (fun i : ℕ => q^i))
    (hq0 : q ≠ 0) (hg : G ≠ 0) (hG : G^2 = ε*q) (n : ℕ) (s : Set Row)
    (h : ∀ w, w ∈ Submodule.span ℂ[X] s ↔ Supported n w ∧ Low n w ∧ Vanish q G n w)
    (u : Fin (n+1) → LaurentPolynomial ℂ) :
    u ∈ Submodule.span (LaurentPolynomial ℂ) (laurentCoordinates n '' s) ↔
      LaurentCriterion q ε n u := by
  have equivalence (w : Row) :
      LaurentCriterion q ε n (laurentCoordinates n w) ↔ Vanish q G n w := by
    rw [laurentCriterion_coordinates_iff hq0,vanish_iff_divisible q G ε hq hq0 hg hG]
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w,hw,rfl⟩ := hv
      exact (equivalence w).mpr ((h w).mp (Submodule.subset_span hw)).2.2
    | zero =>
      intro r hr hn x hx
      simp [laurentRankAt]
    | add _ _ _ _ ho hi => exact ho.add hi
    | smul a _ _ hi => exact hi.smul a
  · intro hu
    obtain ⟨k,w,hs,hl,he⟩ := clear_laurent_tuple u
    have hv : Vanish q G n w := (equivalence w).mp (he.symm ▸ hu.smul (T (k : ℤ)))
    have hw := laurentCoordinates_mem (n := n) ((h w).mpr ⟨hs,hl,hv⟩)
    rw [he] at hw
    have hu' := Submodule.smul_mem _ (T (-(k : ℤ)) : LaurentPolynomial ℂ) hw
    rwa [← mul_smul,← LaurentPolynomial.T_add,neg_add_cancel,LaurentPolynomial.T_zero,
      one_smul] at hu'

end RamifiedSiegelSeries.Local.SiegelModule
