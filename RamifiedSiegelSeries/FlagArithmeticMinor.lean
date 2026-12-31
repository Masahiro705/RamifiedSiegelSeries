module

public import RamifiedSiegelSeries.FlagArithmeticCell

/-! # Legendre symbols of the nonzero Plücker coordinates on the three cells -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag.Arithmetic
open Matrix Local Local.PadicModel Elliptic
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

lemma sym_sq {x : ZMod p} (h : x ≠ 0) : legendre p (x^2) = 1 := by
  unfold legendre
  rw [(quadraticChar_one_iff_isSquare (pow_ne_zero 2 h)).mpr ⟨x,sq x⟩,Int.cast_one]

lemma sym_ne {x : ZMod p} (h : x ≠ 0) : legendre p x ≠ 0 := by
  intro he
  have h' := sym_sq h
  rw [sq,legendre_mul,he,zero_mul] at h'
  exact zero_ne_one h'

lemma sym_even (hω : TameQuadratic (p:ℤ_[p]) ω) (he : ω (-1) = 1) :
    legendre p (-1) = 1 := by
  have h := Hasse.legendre_eq hω (isUnit_one (M := ℤ_[p])).neg
  unfold Hasse.legendre at h
  simpa [legendre,he] using h

def wedgeMinor (p : ℕ) (P : Plane) (i j : Ix 2) : ZMod p :=
  (P.val ![i,j] : ZMod p)

def mixed (p : ℕ) (P : Plane) (i : Fin 2) : ZMod p :=
  wedgeMinor p P (.inl i) (.inr (1-i))

lemma minor_formula (P : Plane) (i j : Ix 2) :
    wedgeMinor p P i j = ((liftFrame P).val (.inr 0) i : ZMod p) * (liftFrame P).val (.inr 1) j -
      ((liftFrame P).val (.inr 0) j : ZMod p) * (liftFrame P).val (.inr 1) i := by
  rw [wedgeMinor,← liftFrame_spec P]
  simp [plucker,det_fin_two]

theorem detC (P : Plane) :
    (C p P).det = wedgeMinor p P (.inl 0) (.inl 1) := by rw [minor_formula,det_fin_two]; rfl

theorem detD (P : Plane) :
    (D p P).det = wedgeMinor p P (.inr 0) (.inr 1) := by rw [minor_formula,det_fin_two]; rfl

lemma mixed_formula (P : Plane) (i : Fin 2) :
    mixed p P i = C p P 0 i * D p P 1 (1-i) - D p P 0 (1-i) * C p P 1 i := by
  rw [mixed,minor_formula]; rfl

variable {P : Plane} {j : Fin (2+1)}

theorem Cell.det_ad (c : Cell p ω P j) : c.a.det * c.d.det = 1 := by
  rw [← det_transpose c.a,← det_mul,c.ad,det_one]

theorem Cell.zero_C (c : Cell p ω P 0) : C p P = 0 := by
  rw [c.left]
  have hz : (weyl (ZMod p) (0 : Fin (2+1))).toBlocks₂₁ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weyl]
  rw [hz,Matrix.zero_mul,Matrix.mul_zero]

theorem Cell.zero_D (c : Cell p ω P 0) : planeWeight p ω 0 P = legendre p (D p P).det := by
  rw [c.right]
  have hz : weyl (ZMod p) (0 : Fin (2+1)) = 1 := weyl_zero _ _
  rw [hz,c.val,
    show (1:Block 2 (ZMod p)).toBlocks₂₁ = 0 by ext; simp [Matrix.toBlocks₂₁],
    show (1:Block 2 (ZMod p)).toBlocks₂₂ = 1 by ext; simp [Matrix.toBlocks₂₂,Matrix.one_apply]]
  simp [det_mul,legendre_mul,mul_comm]

theorem Cell.two_C (c : Cell p ω P 2) : C p P = c.E * c.a := by
  have hw : (weyl (ZMod p) (2 : Fin (2+1))).toBlocks₂₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weyl]
  rw [c.left,hw,Matrix.one_mul]

theorem Cell.two_det (c : Cell p ω P 2) : (C p P).det ≠ 0 := by
  rw [c.two_C,det_mul]
  exact mul_ne_zero c.unitE (left_ne_zero_of_mul (c.det_ad.trans_ne one_ne_zero))

theorem Cell.two_val (c : Cell p ω P 2) : planeWeight p ω 2 P = legendre p (C p P).det := by
  have h : c.a.det ≠ 0 := left_ne_zero_of_mul (c.det_ad.trans_ne one_ne_zero)
  have he : c.a.det = c.d.det * c.a.det^2 := by
    rw [sq,← mul_assoc,mul_comm c.d.det,c.det_ad,one_mul]
  rw [c.two_C,c.val,ite_eq_left rfl,det_mul,legendre_mul,he,legendre_mul,sym_sq h,mul_one,mul_comm]

theorem Cell.one_C (c : Cell p ω P 1) (i j : Fin 2) :
    C p P i j = c.E i 1 * c.a 1 j := by
  rw [c.left]
  simp [weyl,Matrix.mul_apply,Fin.sum_univ_two,diagonal_apply]

theorem Cell.one_D (c : Cell p ω P 1) (i j : Fin 2) :
    D p P i j = c.E i 0 * c.d 0 j + c.E i 1 * c.b 1 j := by
  rw [c.right]
  simp [weyl,Matrix.mul_apply,Fin.sum_univ_two,diagonal_apply,Matrix.one_apply]

theorem Cell.one_det (c : Cell p ω P 1) : (C p P).det = 0 := by
  simp only [det_fin_two,c.one_C]
  ring

theorem Cell.one_ne (c : Cell p ω P 1) : C p P ≠ 0 := by
  have ha : c.a.det ≠ 0 := left_ne_zero_of_mul (c.det_ad.trans_ne one_ne_zero)
  have he := c.unitE
  intro hz
  apply mul_ne_zero he ha
  simp only [det_fin_two]
  have h (i j) := (c.one_C i j).symm.trans (congrArg (fun M => M i j) hz)
  simp only [Matrix.zero_apply] at h
  linear_combination c.E 0 0*c.a 0 0*h 1 1 - c.E 0 0*c.a 0 1*h 1 0 -
    c.E 1 0*c.a 0 0*h 0 1 + c.E 1 0*c.a 0 1*h 0 0

theorem Cell.one_val (c : Cell p ω P 1) (he : legendre p (-1) = 1)
    (i : Fin 2) (hm : mixed p P i ≠ 0) : planeWeight p ω 1 P = legendre p (mixed p P i) := by
  have ha : c.d.det • c.aᵀ = c.d.adjugate := by
    rw [← Matrix.mul_one c.aᵀ,← Matrix.mul_smul,← mul_adjugate,← Matrix.mul_assoc,c.ad,Matrix.one_mul]
  rw [adjugate_fin_two] at ha
  have h : mixed p P i = -c.E.det * c.a 1 i * c.d 0 (1-i) := by
    simp only [mixed_formula,c.one_C,c.one_D,det_fin_two]
    ring
  rw [h] at hm ⊢
  have hn := right_ne_zero_of_mul (left_ne_zero_of_mul hm)
  rw [c.val,ite_eq_left rfl]
  fin_cases i
  · have h' := congrArg (fun M => M 0 1) ha
    simp at h'
    change _ = legendre p (-c.E.det * c.a 1 0 * c.d 0 1)
    change c.a 1 0 ≠ 0 at hn
    rw [show c.d 0 1 = -(c.d.det * c.a 1 0) from
      by rw [h',neg_neg]]
    rw [show -c.E.det * c.a 1 0 * -(c.d.det * c.a 1 0) =
      c.d.det*c.E.det*(c.a 1 0)^2 by ring,legendre_mul,sym_sq hn,mul_one,legendre_mul]
  · have h' := congrArg (fun M => M 1 1) ha
    simp at h'
    change _ = legendre p (-c.E.det * c.a 1 1 * c.d 0 0)
    change c.a 1 1 ≠ 0 at hn
    rw [← h']
    rw [show -c.E.det * c.a 1 1 * (c.d.det * c.a 1 1) =
      (-1)*(c.d.det*c.E.det*(c.a 1 1)^2) by ring,legendre_mul,he,one_mul,
      legendre_mul,sym_sq hn,mul_one,legendre_mul]

end RamifiedSiegelSeries.Spherical.Flag.Arithmetic
