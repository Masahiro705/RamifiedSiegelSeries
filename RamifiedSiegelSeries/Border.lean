module

public import RamifiedSiegelSeries.OpenCell

/-! # Symmetric matrices with one distinguished coordinate -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {R : Type*} [CommRing R] {m : ℕ}

def border (x : R) (y : Fin m → R) (S : Sym m R) : Sym (m+1) R :=
  ⟨Matrix.of (Fin.cons (Fin.cons x y) (fun i => Fin.cons (y i) (S.val i))),
    IsSymm.ext fun i j => by
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [S.property.apply]⟩

omit [CommRing R] in
@[simp] theorem border_zero (x : R) (y : Fin m → R) (S : Sym m R) :
    (border x y S).val 0 0 = x := rfl

omit [CommRing R] in
@[simp] theorem border_row (x : R) (y : Fin m → R) (S : Sym m R) (i : Fin m) :
    (border x y S).val 0 i.succ = y i := by simp [border]

omit [CommRing R] in
@[simp] theorem border_col (x : R) (y : Fin m → R) (S : Sym m R) (i : Fin m) :
    (border x y S).val i.succ 0 = y i := by simp [border]

omit [CommRing R] in
@[simp] theorem border_tail (x : R) (y : Fin m → R) (S : Sym m R) (i j : Fin m) :
    (border x y S).val i.succ j.succ = S.val i j := by simp [border]

def borderEquiv (R : Type*) [CommRing R] (m : ℕ) :
    (R × (Fin m → R) × Sym m R) ≃ Sym (m+1) R where
  toFun a := border a.1 a.2.1 a.2.2
  invFun S := (S.val 0 0, fun i => S.val 0 i.succ,
    ⟨S.val.submatrix Fin.succ Fin.succ, S.property.submatrix _⟩)
  left_inv := by
    rintro ⟨x,y,S⟩
    simp only [border_zero, border_row, Prod.mk.injEq, true_and]
    exact Subtype.ext (Matrix.ext fun i j => border_tail x y S i j)
  right_inv S := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [S.property.apply]

def corner (x : R) (S : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m+1)) (Fin (m+1)) R :=
  Matrix.of (Fin.cons (Fin.cons x 0) (fun i => Fin.cons 0 (S i)))

theorem corner_mul (x z : R) (S T : Matrix (Fin m) (Fin m) R) :
    corner x S * corner z T = corner (x*z) (S*T) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [corner, Matrix.mul_apply, Fin.sum_univ_succ]

theorem corner_diag (x : R) (b : Fin m → R) :
    corner x (diagonal b) = diagonal (Fin.cons x b) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [corner, diagonal_apply, eq_comm (a := (0 : Fin (m+1)))]

theorem corner_one (S : Matrix (Fin m) (Fin m) R) (hS : IsUnit S) :
    IsUnit (corner 1 S) := by
  obtain ⟨u,rfl⟩ := hS
  have he : corner (1:R) (1 : Matrix (Fin m) (Fin m) R) = 1 := by
    rw [← diagonal_one, corner_diag, diagonal_eq_one]
    funext i
    cases i using Fin.cases <;> simp
  exact ⟨⟨corner 1 (↑u),corner 1 (↑u⁻¹), by rw [corner_mul, one_mul, Units.mul_inv, he],
    by rw [corner_mul, one_mul, Units.inv_mul, he]⟩,rfl⟩

theorem corner_action {A : Type*} [CommRing A] (f : A →+* R)
    (g : Matrix (Fin m) (Fin m) A) (x : R) (S : Sym m R) :
    congruence ((corner 1 g).map f) (border x 0 S) =
      border x 0 (congruence (g.map f) S) := by
  have ec (X : Sym m R) : (border x 0 X).val = corner x X.val := rfl
  have hm : (corner 1 g).map f = corner 1 (g.map f) := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [corner]
  have ht : (corner 1 (g.map f))ᵀ = corner 1 (g.map f)ᵀ := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [corner]
  rw [hm]
  apply Subtype.ext
  rw [ec]
  change _ * (border x 0 S).val * _ = _
  rw [ec, ht, corner_mul, corner_mul, one_mul, mul_one]
  rfl

def shearTail (x : R) (y u : Fin m → R) (S : Sym m R) : Sym m R :=
  ⟨Matrix.of fun i j => S.val i j + u i * y j + (y i + u i * x) * u j,
    IsSymm.ext fun i j => by
      simp only [of_apply]
      rw [S.property.apply i j]
      ring⟩

def shearTailEquiv (x : R) (y u : Fin m → R) : Sym m R ≃ Sym m R where
  toFun := shearTail x y u
  invFun := shearTail x (fun i => y i + u i * x) (-u)
  left_inv S := by
    apply Subtype.ext
    ext i j
    simp [shearTail]
    ring
  right_inv S := by
    apply Subtype.ext
    ext i j
    simp [shearTail]
    ring

theorem border_shear (x : R) (y u : Fin m → R) (S : Sym m R) :
    congruence (Elim.shear (Fin.cons 0 u) 0) (border x y S) =
      border x (fun i => y i + u i * x) (shearTail x y u S) := by
  apply Subtype.ext
  dsimp only [congruence, Elim.shear]
  rw [transpose_add, transpose_one, transpose_vecMulVec, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_vecMulVec, mulVec_single_one, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul,
    single_one_vecMul]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [vecMulVec_apply, shearTail, mul_comm]

end RamifiedSiegelSeries.Local
