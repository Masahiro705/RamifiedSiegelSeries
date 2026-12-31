module

public import RamifiedSiegelSeries.Hyperbolic
public import RamifiedSiegelSeries.GunjiPivot
public import RamifiedSiegelSeries.Border

/-!
# Finite Fourier expression for the ramified representation count

The target is the orthogonal sum of the two lines of coefficients 1 and π
and `a` copies of the two lines of coefficients 1 and −1. A map is a family
of linear forms, one for each line. Orthogonality in the symmetric matrix
variable detects equality of the pulled-back quadratic functions.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Matrix

variable {R : Type*} [CommRing R] {n a : ℕ}

/-- Each index selects one plane and one of its two coordinates. -/
abbrev GunjiIndex (a : ℕ) := Fin (a+1) × Bool

abbrev GunjiMap (R : Type*) (n a : ℕ) := GunjiIndex a → Fin n → R

def gunjiLine (π : R) (i : GunjiIndex a) : R :=
  if i.2 then 1 else if i.1 = 0 then π else -1

def gunjiPullback (π : R) (f : GunjiMap R n a) (v : Fin n → R) : R :=
  ∑ i, gunjiLine π i * (f i ⬝ᵥ v)^2

def gunjiMatrix (π : R) (f : GunjiMap R n a) : Matrix (Fin n) (Fin n) R :=
  ∑ i, gunjiLine π i • vecMulVec (f i) (f i)

theorem pair_gunji (π : R) (f : GunjiMap R n a) (S : Matrix (Fin n) (Fin n) R) :
    pair (gunjiMatrix π f) S = ∑ i, gunjiLine π i * quad S (f i) := by
  simp only [gunjiMatrix,quad,← pair_tensor,pair,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem quad_tensor (u v : Fin n → R) :
    quad (vecMulVec v v) u = (u ⬝ᵥ v)^2 := by
  simp only [quad,dotProduct,mulVec,vecMulVec_apply,pow_two,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem gunjiPullback_eq (π : R) (f : GunjiMap R n a) :
    gunjiPullback π f = quad (gunjiMatrix π f) := by
  funext v
  rw [← pair_rankOne,pair_gunji]
  simp only [gunjiPullback,quad_tensor]

variable [Fintype R]

def formMean (φ : AddChar R ℂ) (S : Sym n R) (d : R) : ℂ :=
  (∑ u : Fin n → R, φ (d * quad S.val u)) / (Fintype.card R : ℂ)^n

def gunjiWeight (φ : AddChar R ℂ) (π : R) (a : ℕ) (S : Sym n R) : ℂ :=
  formMean φ S 1 * formMean φ S π * (formMean φ S 1 * formMean φ S (-1)) ^ a

@[simp] theorem formMean_empty (φ : AddChar R ℂ) (S : Sym 0 R) (d : R) :
    formMean φ S d = 1 := by
  simp [formMean,quad,dotProduct,AddChar.map_zero_eq_one]

@[simp] theorem gunjiWeight_empty (φ : AddChar R ℂ) (π : R) (a : ℕ) (S : Sym 0 R) :
    gunjiWeight φ π a S = 1 := by simp [gunjiWeight]

omit [Fintype R] in
theorem quad_border_zero (x : R) (S : Sym n R) (u : R) (v : Fin n → R) :
    quad (border x 0 S).val (Fin.cons u v) = x*u^2 + quad S.val v := by
  simp [quad,mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem formMean_border (φ : AddChar R ℂ) (x : R) (S : Sym n R) (d : R) :
    formMean φ (border x 0 S) d = scalarMean φ (d*x) * formMean φ S d := by
  rw [formMean, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => R)),
    Fintype.sum_prod_type,scalarMean,formMean,div_mul_div_comm,pow_succ',Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change φ (d * quad (border x 0 S).val (Fin.cons u v)) = _
  rw [quad_border_zero,mul_add,← mul_assoc,AddChar.map_add_eq_mul]

omit [Fintype R] in
private theorem char_gunji (φ : AddChar R ℂ) (g : GunjiIndex a → R) :
    φ (∑ i, g i) = ∏ i, φ (g i) := by
  suffices ∀ s : Finset (GunjiIndex a), φ (∑ i ∈ s, g i) = ∏ i ∈ s, φ (g i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

theorem gunji_fourier (φ : AddChar R ℂ) (π : R) (S : Sym n R) (a : ℕ) :
    (∑ f : GunjiMap R n a, φ (pair (gunjiMatrix π f) S.val)) =
      (Fintype.card R : ℂ)^((2*a+2)*n) * gunjiWeight φ π a S := by
  have hn : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (d : R) : (∑ u : Fin n → R, φ (d * quad S.val u)) =
      (Fintype.card R : ℂ)^n * formMean φ S d :=
    (mul_div_cancel₀ _ (pow_ne_zero _ hn)).symm
  simp only [pair_gunji,char_gunji]
  rw [← Fintype.prod_sum (fun i : GunjiIndex a => fun u : Fin n → R =>
    φ (gunjiLine π i * quad S.val u))]
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ,← pow_mul,
    show n * Fintype.card (GunjiIndex a) = (2*a+2)*n by
      simp only [GunjiIndex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; ring]
  congr 1
  rw [Fintype.prod_prod_type,Fin.prod_univ_succ]
  simp [gunjiLine,gunjiWeight]

variable [DecidableEq R]

/-- Actual count of the maps whose pullback equals the given quadratic function. -/
def gunjiCount (π : R) (C : Matrix (Fin n) (Fin n) R) (a : ℕ) : ℕ :=
  Fintype.card {f : GunjiMap R n a // gunjiPullback π f = quad C}

/-- The two powers are kept separate also when there are more constraints than variables. -/
def gunjiDensity (π : R) (C : Matrix (Fin n) (Fin n) R) (a : ℕ) : ℂ :=
  (gunjiCount π C a : ℂ) * (Fintype.card R : ℂ)^(n*(n+1)/2) /
    (Fintype.card R : ℂ)^((2*a+2)*n)

@[simp] theorem gunjiDensity_empty (π : R) (C : Matrix (Fin 0) (Fin 0) R) (a : ℕ) :
    gunjiDensity π C a = 1 := by
  have he (f : GunjiMap R 0 a) : gunjiPullback π f = quad C := by
    funext v
    simp [gunjiPullback,quad,dotProduct]
  simp [gunjiDensity,gunjiCount,Fintype.card_subtype,he,GunjiMap]

theorem gunji_density_fourier {φ : AddChar R ℂ} (hφ : Primitive φ) (π : R)
    (C : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    gunjiDensity π C a = weightedSum φ C (gunjiWeight φ π a) := by
  have hn : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [gunjiDensity,div_eq_iff (pow_ne_zero _ hn),mul_comm (weightedSum _ _ _)]
  trans ∑ f : GunjiMap R n a, ∑ S : Sym n R, φ (pair (gunjiMatrix π f) S.val + -pair C S.val)
  · simp only [symmetric_orthogonality hφ,← gunjiPullback_eq,card_sym,Nat.cast_pow]
    rw [← sum_filter,sum_const,nsmul_eq_mul,gunjiCount,Fintype.card_subtype]
  · rw [sum_comm,weightedSum,Finset.mul_sum]
    refine sum_congr rfl fun S _ => ?_
    simp only [AddChar.map_add_eq_mul,← Finset.sum_mul]
    rw [gunji_fourier,mul_assoc]

end RamifiedSiegelSeries.Local
