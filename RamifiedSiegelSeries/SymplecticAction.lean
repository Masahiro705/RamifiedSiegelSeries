module

public import RamifiedSiegelSeries.FourierCovariance
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The symplectic action on the Heisenberg group

Tuples are rows with entries in the quadratic space. Right multiplication
by the inverse gives a left action. The central term is unchanged because
the alternating pairing is the direct sum pairing with the second row
multiplied by the symplectic matrix J.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Matrix Local

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {n : ℕ}

def rowAction (x : Heis B n) (A : Block n K) : Heis B n :=
  ⟨rightMul x.r A.toBlocks₁₁ + rightMul x.s A.toBlocks₂₁,
   rightMul x.r A.toBlocks₁₂ + rightMul x.s A.toBlocks₂₂, x.z⟩

private theorem rightMul_zero (x : Fin n → V) : rightMul x (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  funext i
  simp [rightMul]

private theorem rightMul_neg (x : Fin n → V) (A : Matrix (Fin n) (Fin n) K) :
    rightMul x (-A) = -rightMul x A := by
  funext i
  simp [rightMul,Finset.sum_neg_distrib]

private theorem rightMul_add_mat (x : Fin n → V) (A C : Matrix (Fin n) (Fin n) K) :
    rightMul x (A+C) = rightMul x A + rightMul x C := by
  funext i
  simp [rightMul,add_smul,Finset.sum_add_distrib]

theorem rowAction_one (x : Heis B n) : rowAction x 1 = x := by
  rw [← fromBlocks_one]
  simp [-fromBlocks_one, rowAction, rightMul_one, rightMul_zero]

theorem rowAction_mul (x : Heis B n) (A C : Block n K) :
    rowAction (rowAction x A) C = rowAction x (A*C) := by
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks C, fromBlocks_multiply]
  apply Heis.ext <;>
    simp [rowAction, rightMul_add, rightMul_mul, rightMul_add_mat, add_left_comm,
      add_comm]

private def rowPair (x y : Heis B n) : K :=
  tuplePair B x.r y.r + tuplePair B x.s y.s

private theorem rowPair_transpose (x y : Heis B n) (A : Block n K) :
    rowPair (rowAction x A) y = rowPair x (rowAction y Aᵀ) := by
  rw [← fromBlocks_toBlocks A, fromBlocks_transpose]
  simp [rowPair, rowAction, tuplePair_rightMul, add_assoc, add_left_comm]

private theorem rowPair_J (hs : ∀ x y, B x y = B y x) (x y : Heis B n) :
    rowPair x (rowAction y (J (Fin n) K)) = tuplePair B x.r y.s - tuplePair B y.r x.s := by
  simp [rowPair, rowAction, J, rightMul_one, rightMul_zero, rightMul_neg,
    tuplePair_symm hs x.s y.r, sub_eq_add_neg]

theorem rowAction_form (hs : ∀ x y, B x y = B y x) (x y : Heis B n)
    (A : symplecticGroup (Fin n) K) :
    tuplePair B (rowAction x A.val).r (rowAction y A.val).s -
      tuplePair B (rowAction y A.val).r (rowAction x A.val).s =
      tuplePair B x.r y.s - tuplePair B y.r x.s := by
  have h : rowPair (rowAction x A.val) (rowAction (rowAction y A.val) (J (Fin n) K)) =
      rowPair x (rowAction y (J (Fin n) K)) := by
    rw [rowPair_transpose, rowAction_mul, rowAction_mul, ← Matrix.mul_assoc, SymplecticGroup.mem_iff.mp A.property]
  rw [rowPair_J hs, rowPair_J hs] at h
  exact h

theorem rowAction_product (hs : ∀ x y, B x y = B y x) (x y : Heis B n)
    (A : symplecticGroup (Fin n) K) :
    rowAction (x*y) A.val = rowAction x A.val * rowAction y A.val := by
  apply Heis.ext
  · simp [rowAction, Heis.mul_def, rightMul_add, add_assoc, add_left_comm, add_comm]
  · simp [rowAction, Heis.mul_def, rightMul_add, add_assoc, add_left_comm, add_comm]
  rw [Heis.mul_def x y, Heis.mul_def, rowAction_form hs]
  rfl

/-- The symplectic action on tuples with fixed central coordinate, by the inverse on the right. -/
def symplecticAction (hs : ∀ x y, B x y = B y x) (n : ℕ) :
    symplecticGroup (Fin n) K →* MulAut (Heis B n) where
  toFun g :=
    { toFun := fun x => rowAction x (g⁻¹).val
      invFun := fun x => rowAction x g.val
      left_inv := fun x => by
        dsimp only
        rw [rowAction_mul, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, rowAction_one]
      right_inv := fun x => by
        dsimp only
        rw [rowAction_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, rowAction_one]
      map_mul' := fun x y => rowAction_product hs x y g⁻¹ }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change rowAction x ((1 : symplecticGroup (Fin n) K)⁻¹).val = x
    rw [inv_one, Submonoid.coe_one, rowAction_one]
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    change rowAction x ((g*h)⁻¹).val = rowAction (rowAction x (h⁻¹).val) (g⁻¹).val
    rw [_root_.mul_inv_rev, Submonoid.coe_mul, rowAction_mul]

theorem symplecticAction_center (hs : ∀ x y, B x y = B y x)
    (g : symplecticGroup (Fin n) K) (z : K) :
    symplecticAction hs n g ⟨0,0,z⟩ = ⟨0,0,z⟩ := by
  change rowAction (⟨0,0,z⟩ : Heis B n) (g⁻¹).val = _
  have hz (A : Matrix (Fin n) (Fin n) K) : rightMul (0 : Fin n → V) A = 0 := by
    funext i; simp [rightMul]
  simp [rowAction, hz]

theorem symplecticAction_neg (hs : ∀ x y, B x y = B y x)
    (g : symplecticGroup (Fin n) K) (x : Heis B n) :
    symplecticAction hs n g ⟨-x.r,-x.s,x.z⟩ =
      ⟨-(symplecticAction hs n g x).r, -(symplecticAction hs n g x).s,
        (symplecticAction hs n g x).z⟩ := by
  change rowAction (⟨-x.r,-x.s,x.z⟩ : Heis B n) (g⁻¹).val =
    ⟨-(rowAction x (g⁻¹).val).r, -(rowAction x (g⁻¹).val).s, (rowAction x (g⁻¹).val).z⟩
  have neg (v : Fin n → V) (A : Matrix (Fin n) (Fin n) K) :
      rightMul (-v) A = -rightMul v A := by
    funext i
    simp [rightMul, Finset.sum_neg_distrib]
  simp [rowAction, neg, add_comm]

def spUpper (S : Sym n K) : symplecticGroup (Fin n) K :=
  ⟨fromBlocks 1 S.val 0 1, upper_symplectic S⟩

def spLevi (a : GeneralLinearGroup (Fin n) K) : symplecticGroup (Fin n) K :=
  ⟨fromBlocks a.val 0 0 (a⁻¹).valᵀ, by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [← Matrix.transpose_mul]⟩

def spWeyl (n : ℕ) (K : Type*) [Field K] : symplecticGroup (Fin n) K :=
  SymplecticGroup.symJ (Fin n) K

theorem symplecticAction_upper (hs : ∀ x y, B x y = B y x) (S : Sym n K) (x : Heis B n) :
    symplecticAction hs n (spUpper S) x = ⟨x.r, x.s - rightMul x.r S.val, x.z⟩ := by
  change rowAction x (↑(spUpper S)⁻¹) = _
  rw [SymplecticGroup.coe_inv]
  simp [spUpper, J, fromBlocks_neg, fromBlocks_multiply, fromBlocks_transpose, show S.valᵀ = S.val from S.property,
    rowAction, rightMul_zero, rightMul_one, rightMul_neg, sub_eq_add_neg, add_comm]

theorem symplecticAction_levi (hs : ∀ x y, B x y = B y x) (a : GeneralLinearGroup (Fin n) K)
    (x : Heis B n) :
    symplecticAction hs n (spLevi a) x =
      ⟨rightMul x.r (a⁻¹).val, rightMul x.s a.valᵀ, x.z⟩ := by
  change rowAction x (↑(spLevi a)⁻¹) = _
  rw [SymplecticGroup.coe_inv]
  simp [spLevi, J, fromBlocks_neg, fromBlocks_multiply, fromBlocks_transpose,
    rowAction, rightMul_zero]

theorem symplecticAction_weyl (hs : ∀ x y, B x y = B y x) (x : Heis B n) :
    symplecticAction hs n (spWeyl n K) x = ⟨-x.s, x.r, x.z⟩ := by
  change rowAction x (↑(spWeyl n K)⁻¹) = _
  rw [SymplecticGroup.coe_inv', spWeyl, SymplecticGroup.coe_J, Matrix.J_inv]
  simp [J, fromBlocks_neg, rowAction, rightMul_zero, rightMul_one, rightMul_neg]

theorem symplecticAction_weyl_inv (hs : ∀ x y, B x y = B y x) (x : Heis B n) :
    symplecticAction hs n (spWeyl n K)⁻¹ x = ⟨x.s, -x.r, x.z⟩ := by
  change rowAction x (↑((spWeyl n K)⁻¹)⁻¹) = _
  rw [inv_inv, spWeyl, SymplecticGroup.coe_J]
  simp [J, rowAction, rightMul_zero, rightMul_one, rightMul_neg]

theorem spWeyl_four (n : ℕ) (K : Type*) [Field K] : (spWeyl n K)^4 = 1 := by
  apply Subtype.ext
  simp only [show (4:ℕ) = 2+2 from rfl, pow_add, sq, Submonoid.coe_mul, spWeyl,
    SymplecticGroup.coe_J, J_squared, Submonoid.coe_one, neg_mul_neg, one_mul]

theorem spWeyl_upper_cube (n : ℕ) (K : Type*) [Field K] :
    ((spWeyl n K)⁻¹ * spUpper (⟨1, Matrix.isSymm_one⟩ : Sym n K))^3 = 1 := by
  apply Subtype.ext
  simp only [pow_succ, pow_zero, one_mul, Submonoid.coe_mul, SymplecticGroup.coe_inv',
    spWeyl, SymplecticGroup.coe_J, Matrix.J_inv, Submonoid.coe_one, spUpper]
  simp [J, fromBlocks_neg, fromBlocks_multiply, fromBlocks_one]

theorem spLevi_mul (a b : GeneralLinearGroup (Fin n) K) :
    spLevi (a*b) = spLevi a * spLevi b := by
  apply Subtype.ext
  simp [spLevi, _root_.mul_inv_rev, fromBlocks_multiply, transpose_mul]

theorem spLevi_one (n : ℕ) (K : Type*) [Field K] :
    spLevi (1 : GeneralLinearGroup (Fin n) K) = 1 := by
  apply Subtype.ext
  simp [spLevi]

theorem spLevi_bruhat (a : GeneralLinearGroup (Fin n) K) (ha : a.val.IsSymm)
    (hi : (a⁻¹).val.IsSymm) :
    spUpper ⟨a.val,ha⟩ * spWeyl n K * spUpper ⟨(a⁻¹).val,hi⟩ * spWeyl n K *
      spUpper ⟨a.val,ha⟩ = spLevi a * spWeyl n K := by
  apply Subtype.ext
  simp [spUpper, spLevi, spWeyl, J, fromBlocks_multiply]
  simpa using hi.eq.symm

private theorem sp_parabolic {P Q D : Matrix (Fin n) (Fin n) K}
    (h : fromBlocks P Q 0 D ∈ symplecticGroup (Fin n) K) :
    ∃ (S : Sym n K) (a : GeneralLinearGroup (Fin n) K),
      fromBlocks P Q 0 D = (spUpper S * spLevi a).val := by
  have hd := long_parabolic_det h
  have hi := nonsing_inv_mul D ((isUnit_iff_isUnit_det _).mp hd)
  have hj := mul_nonsing_inv D ((isUnit_iff_isUnit_det _).mp hd)
  have hp := (SymplecticGroup.fromBlocks_mem_iff.mp h).2.2
  rw [transpose_zero, Matrix.zero_mul, sub_zero] at hp
  have hp' : Pᵀ = D⁻¹ := hd.mul_right_cancel (hp.trans hi.symm)
  let a : GeneralLinearGroup (Fin n) K := ⟨P, Dᵀ,
    by rw [← transpose_transpose P, hp', ← transpose_mul, hj, transpose_one],
    by rw [← transpose_transpose P, hp', ← transpose_mul, hi, transpose_one]⟩
  refine ⟨⟨_, upper_fraction_symm h hd⟩, a, ?_⟩
  change fromBlocks P Q 0 D = fromBlocks 1 (Q*D⁻¹) 0 1 * fromBlocks P 0 0 Dᵀᵀ
  simp [fromBlocks_multiply, Matrix.mul_assoc, hi]

/-- Every symplectic matrix over a field is a product of three upper
translations, one Levi element and three Weyl factors. -/
theorem sp_decomposition (g : symplecticGroup (Fin n) K) :
    ∃ (S : Sym n K) (a : GeneralLinearGroup (Fin n) K) (T U : Sym n K),
      g = spUpper S * spLevi a * spWeyl n K * spUpper T *
        (spWeyl n K * spUpper U * (spWeyl n K)⁻¹) := by
  obtain ⟨A,B,C,D,he⟩ : ∃ A B C D, g.val = fromBlocks A B C D :=
    ⟨_,_,_,_,(fromBlocks_toBlocks g.val).symm⟩
  have hg := g.property
  rw [he] at hg
  obtain ⟨X, _, hu⟩ := exists_lower_translation (π := (1:K)) (by simp) hg
  let U := integralSym K X
  have hU := mul_mem hg (lower_symplectic U)
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, zero_add] at hU
  obtain ⟨T,P,Q,hP,hfactor⟩ := open_factorization hU hu
  obtain ⟨S,a,hsa⟩ := sp_parabolic hP
  refine ⟨S,a,T,U,?_⟩
  have hcell : (spWeyl n K * spUpper T).val = bigCell T := by
    simp [spWeyl, spUpper, J, bigCell, fromBlocks_multiply]
  have hlow : (spWeyl n K * spUpper U * (spWeyl n K)⁻¹).val =
      fromBlocks 1 0 (-U.val) 1 := by
    simp only [Submonoid.coe_mul, SymplecticGroup.coe_inv', spWeyl, SymplecticGroup.coe_J,
      Matrix.J_inv, spUpper]
    simp [J, fromBlocks_neg, fromBlocks_multiply]
  apply Subtype.ext
  rw [mul_assoc (spUpper S * spLevi a), Submonoid.coe_mul, hlow, Submonoid.coe_mul, hcell,
    ← hsa, ← hfactor, he]
  simp [fromBlocks_multiply]

/-- The three families determine any monoid representation, even when
the target is the monoid of linear endomorphisms. -/
theorem symplectic_hom_ext {M : Type*} [Monoid M] {f g : symplecticGroup (Fin n) K →* M}
    (hu : ∀ S : Sym n K, f (spUpper S) = g (spUpper S))
    (hl : ∀ a, f (spLevi a) = g (spLevi a))
    (hw : f (spWeyl n K) = g (spWeyl n K)) : f = g := by
  have hi : (spWeyl n K)⁻¹ = (spWeyl n K)^3 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', spWeyl_four]
  apply MonoidHom.ext
  intro x
  obtain ⟨S,a,T,U,rfl⟩ := sp_decomposition x
  simp only [hi, map_mul, map_pow, hu, hl, hw]

end RamifiedSiegelSeries.FiniteFourier
