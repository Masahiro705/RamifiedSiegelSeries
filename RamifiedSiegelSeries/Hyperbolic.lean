module

public import RamifiedSiegelSeries.HyperbolicPlane
public import RamifiedSiegelSeries.CardSym

/-!
# The hyperbolic representation number as a finite Siegel sum

Let `H(x,y)=xy`. A linear map into a sum of `a` hyperbolic planes is encoded
by `a` pairs of linear forms. We count all maps pulling that quadratic form
back to the function `v ↦ vᵀCv`. No nonsingularity, rank condition, or
invertibility of 2 is required.

The same finite sum is evaluated in two orders. The symmetric-matrix
variable detects equality of quadratic functions. Each independent pair
of linear forms contributes one reciprocal image size.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Matrix

variable {R : Type*} [CommRing R] {n a : ℕ}

/-- Coefficients of a map to the orthogonal sum of `a` hyperbolic planes. -/
abbrev HyperMap (R : Type*) (n a : ℕ) := Fin a → (Fin n → R) × (Fin n → R)

/-- Pull back the sum of the products of the coordinate pairs. -/
def hyperbolicPullback (f : HyperMap R n a) (v : Fin n → R) : R :=
  ∑ t, ((f t).1 ⬝ᵥ v) * ((f t).2 ⬝ᵥ v)

/-- A coefficient matrix of the pullback. Symmetrizing would introduce a factor of two. -/
def hyperbolicMatrix (f : HyperMap R n a) : Matrix (Fin n) (Fin n) R :=
  ∑ t, vecMulVec (f t).1 (f t).2

theorem pair_hyperbolic (f : HyperMap R n a) (S : Matrix (Fin n) (Fin n) R) :
    pair (hyperbolicMatrix f) S = ∑ t, (f t).1 ⬝ᵥ (S *ᵥ (f t).2) := by
  simp only [hyperbolicMatrix, ← pair_tensor, pair, Matrix.sum_apply, Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem hyperbolicPullback_eq (f : HyperMap R n a) :
    hyperbolicPullback f = quad (hyperbolicMatrix f) := by
  funext v
  rw [← pair_rankOne, pair_hyperbolic]
  refine sum_congr rfl fun t _ => ?_
  simp only [dotProduct, Matrix.mulVec, vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

private def symTranslation (B : Sym n R) : Sym n R ≃ Sym n R where
  toFun S := ⟨B.val + S.val, B.property.add S.property⟩
  invFun S := ⟨S.val - B.val, S.property.sub B.property⟩
  left_inv _ := Subtype.ext (add_sub_cancel_left ..)
  right_inv _ := Subtype.ext (add_sub_cancel ..)

private theorem pair_translate (C B S : Matrix (Fin n) (Fin n) R) (t : R) :
    pair C (t • B + S) = t * pair C B + pair C S := by
  simp only [pair, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    sum_add_distrib, Finset.mul_sum, mul_left_comm t]

variable [Fintype R] [DecidableEq R] {ψ : AddChar R ℂ}

/-- Orthogonality in the symmetric-matrix variable. -/
theorem symmetric_orthogonality (hψ : Primitive ψ) (D C : Matrix (Fin n) (Fin n) R) :
    (∑ S : Sym n R, ψ (pair D S.val + -pair C S.val)) =
      if quad D = quad C then (Fintype.card (Sym n R) : ℂ) else 0 := by
  split
  · rename_i h
    have he := (quad_eq_iff_pair D C).mp h
    simp only [he, add_neg_cancel, AddChar.map_zero_eq_one, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
  · rename_i h
    obtain ⟨B, hb⟩ := not_forall.mp (fun he => h ((quad_eq_iff_pair D C).mpr he))
    obtain ⟨t, ht⟩ := hψ _ (sub_ne_zero.mpr hb)
    apply vanish_of_translation _ (symTranslation ⟨t • B.val, B.property.smul t⟩) ht
    intro S
    change ψ (pair D (t • B.val + S.val) + -pair C (t • B.val + S.val)) = _
    rw [pair_translate, pair_translate, ← AddChar.map_add_eq_mul]
    congr 1
    ring

omit [Fintype R] [DecidableEq R] in
private theorem char_sum (ψ : AddChar R ℂ) (f : Fin a → R) :
    ψ (∑ t, f t) = ∏ t, ψ (f t) := by
  suffices ∀ s : Finset (Fin a), ψ (∑ t ∈ s, f t) = ∏ t ∈ s, ψ (f t) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert t s ht ih => rw [sum_insert ht, prod_insert ht, AddChar.map_add_eq_mul, ih]

theorem hyperbolic_fourier (hψ : Primitive ψ) (S : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    (∑ f : HyperMap R n a, ψ (pair (hyperbolicMatrix f) S)) =
      (Fintype.card R : ℂ)^(2*a*n) * (1 / (imageSize S : ℂ))^a := by
  simp only [pair_hyperbolic, char_sum]
  rw [← Fintype.prod_sum (fun _ : Fin a => fun t : (Fin n → R) × (Fin n → R) =>
    ψ (t.1 ⬝ᵥ (S *ᵥ t.2))), prod_const, card_univ, Fintype.card_fin,
    hyperbolic_plane hψ, mul_pow, ← pow_mul, Nat.mul_right_comm]

/-- The number of representations of a quadratic form by a sum of hyperbolic planes. -/
def hyperbolicCount (C : Matrix (Fin n) (Fin n) R) (a : ℕ) : ℕ :=
  Fintype.card {f : HyperMap R n a // hyperbolicPullback f = quad C}

/-- Cleared form of the finite density identity, valid even if `2*a*n < n*(n+1)/2`. -/
theorem hyperbolic_density (hψ : Primitive ψ) (C : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    (hyperbolicCount C a : ℂ) * (Fintype.card R : ℂ)^(n*(n+1)/2) =
      (Fintype.card R : ℂ)^(2*a*n) *
        weightedSum ψ C (fun S => (1 / (imageSize S.val : ℂ))^a) := by
  trans ∑ f : HyperMap R n a, ∑ S : Sym n R, ψ (pair (hyperbolicMatrix f) S.val + -pair C S.val)
  · simp only [symmetric_orthogonality hψ, ← hyperbolicPullback_eq, card_sym, Nat.cast_pow]
    rw [← sum_filter, sum_const, nsmul_eq_mul, hyperbolicCount, Fintype.card_subtype]
  · rw [sum_comm, weightedSum, Finset.mul_sum]
    refine sum_congr rfl fun S _ => ?_
    simp only [AddChar.map_add_eq_mul, ← Finset.sum_mul]
    rw [hyperbolic_fourier hψ, mul_assoc]

/-- The usual density normalization when the exponent is nonnegative. -/
theorem hyperbolic_density_normalized (hψ : Primitive ψ) (C : Matrix (Fin n) (Fin n) R)
    (a : ℕ) (ha : n*(n+1)/2 ≤ 2*a*n) :
    (hyperbolicCount C a : ℂ) / (Fintype.card R : ℂ)^(2*a*n - n*(n+1)/2) =
      weightedSum ψ C (fun S => (1 / (imageSize S.val : ℂ))^a) := by
  have hn : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_iff (pow_ne_zero _ hn)]
  apply mul_right_cancel₀ (pow_ne_zero (n*(n+1)/2) hn)
  rw [hyperbolic_density hψ, mul_assoc (weightedSum _ _ _), ← pow_add, Nat.sub_add_cancel ha,
    mul_comm (weightedSum _ _ _)]

end RamifiedSiegelSeries.Local
