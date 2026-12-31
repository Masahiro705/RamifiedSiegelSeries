module

public import RamifiedSiegelSeries.TrivialHasseFormula

/-! # The discriminant valuation and conic sign on the actual diagonal matrices -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse.Trivial
open Local Local.PadicModel Insertion Filter Matrix
open scoped Topology Classical

variable {p m e : ℕ} [Fact p.Prime]

open Finset

def discriminant (T : Matrix (Fin m) (Fin m) ℤ_[p]) : ℤ_[p] :=
  (-4)^(m/2) * T.det

def matrixValue (T : Matrix (Fin m) (Fin m) ℤ_[p]) : ℂ :=
  if h : discriminant T ≠ 0 then
    if (discriminant T).valuation%2=0
    then legendre (PadicInt.unitCoeff h : ℤ_[p]) else 0
  else 0

/-- For a diagonal matrix, the product of its conic signs and the determinant correction. -/
def diagonalZeta (T : Matrix (Fin m) (Fin m) ℤ_[p]) : ℂ :=
  conicInvariant (fun i => (T i i : ℚ_[p])) *
    conicSign (T.det : ℚ_[p]) ((-1)^(m/2) * (T.det : ℚ_[p]))

lemma unit_val {u : ℤ_[p]} (hu : IsUnit u) : u.valuation = 0 := by
  obtain ⟨a,rfl⟩ := hu
  have h := PadicInt.valuation_mul a.ne_zero a⁻¹.ne_zero
  rw [a.mul_inv,PadicInt.valuation_one] at h
  omega

theorem discr_split (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) :
    discriminant (diagonal (diagonalData (p:ℤ_[p]) A α)) =
      (p:ℤ_[p])^(∑ i, A i) * discUnit α := by
  simp only [discriminant,det_diagonal,diagonalData,prod_mul_distrib,
    prod_pow_eq_pow_sum,discUnit]
  ring

theorem discr_data (h2 : p ≠ 2) (A : Fin m → ℕ) {α : Fin m → ℤ_[p]}
    (hα : ∀ i, IsUnit (α i)) :
    let T := diagonal (diagonalData (p:ℤ_[p]) A α)
    discriminant T ≠ 0 ∧ (discriminant T).valuation = ∑ i, A i ∧
    matrixValue T = localValue A α := by
  intro T
  have hu := discUnit_isUnit h2 hα
  have hn : discriminant T ≠ 0 := by
    unfold T
    rw [discr_split]
    exact mul_ne_zero (NeZero.ne _) hu.ne_zero
  have hv : (discriminant T).valuation = ∑ i, A i := by
    unfold T
    rw [discr_split,PadicInt.valuation_p_pow_mul _ _ hu.ne_zero,unit_val hu,add_zero]
  have h : (PadicInt.unitCoeff hn : ℤ_[p]) = discUnit α := by
    apply mul_right_cancel₀ (show (p:ℤ_[p])^(∑ i, A i) ≠ 0 from NeZero.ne _)
    rw [← hv,← PadicInt.unitCoeff_spec hn,hv,mul_comm (discUnit α)]
    exact discr_split _ _
  refine ⟨hn,hv,?_⟩
  rw [matrixValue,dite_eq_left hn,hv,h,localValue]

lemma conicSign_swap {K : Type*} [Field K] (a b : K) : conicSign a b = conicSign b a := by
  unfold conicSign
  by_cases h : Soluble a b
  · rw [ite_eq_left h,ite_eq_left ((soluble_comm a b).mp h)]
  rw [ite_eq_right h,ite_eq_right (mt (soluble_comm b a).mp h)]

theorem conicInvariant_move (v : Fin m → ℚ_[p]) (x : ℚ_[p]) :
    conicInvariant (Fin.cons x v) = conicInvariant (extend v x) := by
  unfold conicInvariant
  conv_lhs => simp only [Fin.prod_univ_succ (n := m),Fin.cons_zero,Fin.cons_succ,Fin.zero_le,
    Fin.succ_le_succ_iff,show ∀ i : Fin m, ¬i.succ ≤ 0 from fun i => not_le.mpr (Fin.succ_pos i),ite_true,ite_false,one_mul]
  conv_rhs => simp only [Fin.prod_univ_castSucc (n := m),extend_last,extend_old,Fin.le_last,
    Fin.castSucc_le_castSucc_iff,show ∀ i : Fin m, ¬Fin.last m ≤ i.castSucc by
      intro i; exact not_le.mpr (Fin.castSucc_lt_last i),
    ite_true,ite_false,prod_const_one,one_mul,prod_mul_distrib]
  simp_rw [conicSign_swap x]
  ring

theorem det_raise (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) (a : ℤ_[p]) (e : ℕ) :
    (raiseForm (p:ℤ_[p]) A α a e).det =
      (diagonal (diagonalData (p:ℤ_[p]) (extend A e) (extend α a))).det := by
  rw [raiseForm,det_diagonal,det_diagonal,Fin.prod_univ_succ,Fin.prod_univ_castSucc]
  simp [diagonalData,mul_comm]

theorem zeta_matrix (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) :
    diagonalZeta (diagonal (diagonalData (p:ℤ_[p]) A α)) = conicZeta A α := by
  simp only [diagonalZeta,conicZeta,diagonal_apply_eq,diagonalData,lines,
    det_diagonal,← PadicInt.algebraMap_apply,map_prod,map_mul,map_pow,map_natCast]
  rfl

theorem zeta_raise (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) (a : ℤ_[p]) (e : ℕ) :
    diagonalZeta (raiseForm (p:ℤ_[p]) A α a e) =
      conicZeta (extend A e) (extend α a) := by
  rw [← zeta_matrix,diagonalZeta,diagonalZeta,det_raise]
  congr 1
  let v := lines A α
  let x := (p:ℚ_[p])^e * a
  have hf : (fun i => ((raiseForm (p:ℤ_[p]) A α a e) i i : ℚ_[p])) = Fin.cons x v := by
    funext i
    cases i using Fin.cases <;> simp [raiseForm,x,v,lines,diagonalData]
  have hg : (fun i => ((diagonal (diagonalData (p:ℤ_[p]) (extend A e) (extend α a))) i i :
      ℚ_[p])) = extend v x := by
    funext i
    cases i using Fin.lastCases <;> simp [x,v,lines,diagonalData]
  rw [hf,hg]
  exact conicInvariant_move v x

/-- Gunji's quotient read directly from the pair N₀,N of diagonal matrices.
Our integral puts the distinguished entry at index 0. -/
def matrixStep (T : Matrix (Fin m) (Fin m) ℤ_[p]) (R : Matrix (Fin (m+1)) (Fin (m+1)) ℤ_[p])
    (σ : ℂ) : ℂ :=
  let z := (Real.sqrt p : ℂ)
  let W := z^(m+1) * (p:ℂ)^(-σ)
  let e := (R 0 0).valuation
  let d₀ := (discriminant T).valuation
  let d := (discriminant R).valuation
  if m%2=1 then
    let χ := matrixValue R
    diagonalZeta T * z^d₀ * (z*W)^(e+2-d%2) * (1-W^2) * (1-χ/(z*(z*W))) / (1-χ*W)
  else
    let χ := matrixValue T
    (-diagonalZeta R) * z^d * W^(e+2-d₀%2) * (1-(z*W)^2) * (1-χ*z/W) / (1-χ*(z*W))

theorem matrixStep_eq (h2 : p ≠ 2) (A : Fin m → ℕ) {α : Fin m → ℤ_[p]} {a : ℤ_[p]}
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (e : ℕ) (σ : ℂ) :
    matrixStep (diagonal (diagonalData (p:ℤ_[p]) A α)) (raiseForm (p:ℤ_[p]) A α a e) σ =
      conicStep A α a e σ := by
  have hu : ∀ i, IsUnit (extend α a i) := by
    intro i
    cases i using Fin.lastCases <;> simp [ha,hα]
  have he : (raiseForm (p:ℤ_[p]) A α a e 0 0).valuation = e := by
    rw [raiseForm,diagonal_apply_eq,Fin.cons_zero,PadicInt.valuation_p_pow_mul _ _ ha.ne_zero,
      unit_val ha,add_zero]
  let U := diagonal (diagonalData (p:ℤ_[p]) (extend A e) (extend α a))
  have hd : discriminant (raiseForm (p:ℤ_[p]) A α a e) = discriminant U := by
    rw [discriminant,discriminant,det_raise]
  have hc : matrixValue (raiseForm (p:ℤ_[p]) A α a e) = matrixValue U := by
    unfold matrixValue
    rw [hd]
  obtain ⟨_,ht,hv⟩ := discr_data h2 A hα
  obtain ⟨_,ht',hv'⟩ := discr_data h2 (extend A e) hu
  rw [Fin.sum_univ_castSucc] at ht'
  simp only [extend_old,extend_last] at ht'
  unfold matrixStep conicStep denominator numerator
  dsimp only
  rw [hd,hc,ht,hv,zeta_matrix,zeta_raise]
  unfold U
  rw [ht',hv',he]
  split <;> rfl

end RamifiedSiegelSeries.Hasse.Trivial
