module

public import RamifiedSiegelSeries.Truncation
public import RamifiedSiegelSeries.LevelProjection
public import RamifiedSiegelSeries.Hyperbolic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Log

/-! # Finite Siegel polynomials and stabilization of representation densities

The length is computed from the cardinality of the image. Its interpretation
as an exponent of q will only be used after that cardinality is shown to
be a power of q. Descent itself works for an arbitrary function of the size.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Polynomial

variable {n r a h e : ℕ}

section Finite
variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

def siegelPolynomial (q : ℕ) (ψ : AddChar R ℂ) (T : Matrix (Fin n) (Fin n) R) : ℂ[X] :=
  ∑ S : Sym n R, C (ψ (-pair T S.val)) * X ^ Nat.log q (imageSize S.val)

theorem siegelPolynomial_eval (q : ℕ) (ψ : AddChar R ℂ)
    (T : Matrix (Fin n) (Fin n) R) (x : ℂ) :
    eval x (siegelPolynomial q ψ T) =
      weightedSum ψ T (fun S => x^Nat.log q (imageSize S.val)) := by
  simp only [siegelPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, weightedSum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Finite hyperbolic densities with the volume factor in the numerator,
so that the definition also covers a = 0 and small target ranks. -/
def density (T : Matrix (Fin n) (Fin n) R) (a : ℕ) : ℂ :=
  (hyperbolicCount T a : ℂ) * (Fintype.card R : ℂ)^(n*(n+1)/2) /
    (Fintype.card R : ℂ)^(2*a*n)

theorem density_eq {ψ : AddChar R ℂ} (hψ : Primitive ψ)
    (T : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    density T a = weightedSum ψ T (fun S => (1 / (imageSize S.val : ℂ))^a) := by
  have hn : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [density, hyperbolic_density hψ, mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]

theorem interpolate {ψ : AddChar R ℂ} (hψ : Primitive ψ) {q : ℕ} (hq : 1 < q)
    (hp : ∀ S : Sym n R, ∃ l : ℕ, imageSize S.val = q^l)
    (T : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    eval ((1/(q:ℂ))^a) (siegelPolynomial q ψ T) = density T a := by
  rw [siegelPolynomial_eval, density_eq hψ]
  unfold weightedSum
  refine sum_congr rfl fun S _ => ?_
  obtain ⟨l,hl⟩ := hp S
  dsimp only
  rw [hl, Nat.log_pow hq, Nat.cast_pow, ← pow_mul, Nat.mul_comm, pow_mul, div_pow, one_pow]

/-- The polynomial is uniquely determined by all its hyperbolic densities. -/
theorem siegelPolynomial_unique {ψ : AddChar R ℂ} (hψ : Primitive ψ) {q : ℕ} (hq : 1 < q)
    (hp : ∀ S : Sym n R, ∃ l : ℕ, imageSize S.val = q^l)
    (T : Matrix (Fin n) (Fin n) R) (P : ℂ[X])
    (hP : ∀ a : ℕ, eval ((1/(q:ℂ))^a) P = density T a) :
    P = siegelPolynomial q ψ T := by
  have hinj : Function.Injective (fun a : ℕ => (1/(q:ℂ))^a) := by
    have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
    intro a b he
    simp only [one_div, inv_pow, inv_inj] at he
    refine (show StrictMono (fun i : ℕ => (q:ℝ)^i) from fun _ _ hi =>
      pow_lt_pow_right₀ hq' hi).injective ?_
    apply Complex.ofReal_injective
    simpa using he
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨a, rfl⟩
  exact (hP a).trans (interpolate hψ hq hp T a).symm

end Finite

variable {O : Type*} [CommRing O] [IsDomain O] {π : O} {T : Matrix (Fin n) (Fin n) O}
  [Fintype (Level π r)] [DecidableEq (Level π r)]
  [Fintype (Level π (r+1))] [DecidableEq (Level π (r+1))]
  {ψ : AddChar (Level π (r+1)) ℂ}

/-- Every function of the image cardinality descends, with no invariance
or lift hypothesis left for the user to supply. -/
theorem imageSum_level (hπ : π ≠ 0) (hb : PolarBound π h T)
    (he : (2:O) ∣ π^e ∨ h ≤ e) (hd : h+1+min h e ≤ r)
    (hψ : Primitive ψ) (w : ℕ → ℂ) :
    weightedSum ψ (reduceMatrix π (r+1) T) (fun S => w (imageSize S.val)) =
      weightedSum (lowerChar π r ψ) (reduceMatrix π r T) (fun S => w (imageSize S.val)) := by
  exact weightedSum_level hπ hb he (show cutoff h 1 e ≤ r by unfold cutoff; omega)
    hψ (imageSize_invariant _ _ _ w) (fun _ => rfl) (fun S => congrArg w (imageSize_timesPi hπ r S))

theorem density_level (hπ : π ≠ 0) (hb : PolarBound π h T)
    (he : (2:O) ∣ π^e ∨ h ≤ e) (hd : h+1+min h e ≤ r)
    (hψ : Primitive ψ) (a : ℕ) :
    density (reduceMatrix π (r+1) T) a = density (reduceMatrix π r T) a := by
  rw [density_eq hψ, density_eq (lowerChar_primitive hπ hψ)]
  exact imageSum_level hπ hb he hd hψ (fun m => (1/(m:ℂ))^a)

theorem siegelPolynomial_level (hπ : π ≠ 0) (hb : PolarBound π h T)
    (he : (2:O) ∣ π^e ∨ h ≤ e) (hd : h+1+min h e ≤ r)
    (hψ : Primitive ψ) (q : ℕ) :
    siegelPolynomial q ψ (reduceMatrix π (r+1) T) =
      siegelPolynomial q (lowerChar π r ψ) (reduceMatrix π r T) := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
  intro x _
  simp only [Set.mem_ofPred_eq, siegelPolynomial_eval]
  exact imageSum_level hπ hb he hd hψ (fun m => x^Nat.log q m)

end RamifiedSiegelSeries.Local
