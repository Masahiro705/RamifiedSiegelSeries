module

public import RamifiedSiegelSeries.ThetaResidue
public import RamifiedSiegelSeries.GlobalThetaModular

/-! # Theta series from self-dual codes over an arbitrary even modulus

The self-duality condition alone implies the cardinality of the code.
The weight condition kills the translation multiplier.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.Residue
open Complex UpperHalfPlane Finset Filter
open scoped Manifold Topology Real Classical

variable {M k : ℕ} [NeZero M]

structure Code (M k : ℕ) where
  evenMod : Even M
  words : AddSubgroup (Fin (2*k) → ZMod M)
  even : ∀ x ∈ words, (2*M:ℤ) ∣ ∑ i, ((x i).val:ℤ)^2
  dual : ∀ y, y ∈ words ↔ ∀ x ∈ words, ∑ i, x i * y i = 0

private theorem char_cancel {A : Type*} [AddCommGroup A] [Fintype A] (f : A → ZMod M)
    (hf : ∀ a b, f (a+b) = f a + f b) (u : A) (hu : f u ≠ 0) :
    ∑ x, ZMod.stdAddChar (f x) = 0 := by
  have h := Equiv.sum_comp (Equiv.addLeft u) (fun x => ZMod.stdAddChar (f x))
  simp only [show ∀ x : A, Equiv.addLeft u x = u + x by intro; rfl,hf,AddChar.map_add_eq_mul,← Finset.mul_sum] at h
  by_contra hne
  exact hu (ZMod.injective_stdAddChar
    (((mul_eq_right₀ hne).mp h).trans ZMod.stdAddChar.map_zero_eq_one.symm))

private theorem fourier_one (a : ZMod M) :
    fourier (fun _ => 1) a = if a = 0 then (M:ℂ) else 0 := by
  by_cases h : a = 0
  · simp [fourier,h,ZMod.card]
  simp only [fourier,mul_one,ite_eq_right h]
  exact char_cancel (fun b => a*b) (fun x y => mul_add a x y) 1 (by simpa)

private theorem char_sum {d : ℕ} (x : Fin d → ZMod M) :
    ZMod.stdAddChar (∑ i, x i) = ∏ i, ZMod.stdAddChar (x i) := by
  have h := map_prod (ZMod.stdAddChar (N := M)).toMonoidHom
    (fun i => Multiplicative.ofAdd (x i)) univ
  rw [← ofAdd_sum] at h
  exact h

variable (C : Code M k)

def enumerator (f : ZMod M → ℂ) := ∑ x : C.words, ∏ i, f (x.val i)

theorem orthogonal (y : Fin (2*k) → ZMod M) :
    ∑ x : C.words, ZMod.stdAddChar (∑ i, x.val i * y i) =
      if y ∈ C.words then (Nat.card C.words : ℂ) else 0 := by
  by_cases hy : y ∈ C.words
  · simp [hy,(C.dual y).mp hy _ (Subtype.property _),Nat.card_eq_fintype_card]
  rw [ite_eq_right hy]
  have h := mt (C.dual y).mpr hy
  push Not at h
  obtain ⟨u,hu,hne⟩ := h
  exact char_cancel (fun x : C.words => ∑ i, x.val i * y i)
    (fun a b => by simp [add_mul,sum_add_distrib]) ⟨u,hu⟩ hne

theorem macWilliams (f : ZMod M → ℂ) :
    enumerator C (fourier f) = Nat.card C.words * enumerator C f := by
  have he (x : C.words) : (∏ i, fourier f (x.val i)) =
      ∑ y : Fin (2*k) → ZMod M, ZMod.stdAddChar (∑ i, x.val i * y i) * ∏ i, f (y i) := by
    unfold fourier
    rw [Fintype.prod_sum]
    simp only [prod_mul_distrib,char_sum]
  rw [enumerator]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← sum_mul,orthogonal,ite_mul,zero_mul]
  rw [← sum_filter,sum_subtype _ (by simp : ∀ y, y ∈ univ.filter (· ∈ C.words) ↔ y ∈ C.words)]
  exact (Finset.mul_sum _ _ _).symm

theorem code_card : Nat.card C.words = M^k := by
  have he := macWilliams C (fun _ => 1)
  have h (x : C.words) : (∏ i, fourier (fun _ => 1) (x.val i)) =
      if x = 0 then (M:ℂ)^(2*k) else 0 := by
    by_cases hx : x = 0
    · simp [hx,fourier_one]
    rw [ite_eq_right hx]
    have : ∃ i, x.val i ≠ 0 := by
      by_contra! h
      exact hx (Subtype.ext (funext h))
    obtain ⟨i,hi⟩ := this
    exact prod_eq_zero (mem_univ i) (by simp [fourier_one,hi])
  simp only [enumerator,h,sum_ite_eq',mem_univ,ite_true,prod_const_one,sum_const,card_univ,
    nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card,← sq] at he
  conv_lhs at he => rw [mul_comm 2 k,pow_mul]
  exact Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) (by exact_mod_cast he.symm)

def codeTheta (z : ℍ) := enumerator C (theta z)

theorem codeTheta_T (z : ℍ) : codeTheta C (ModularGroup.T • z) = codeTheta C z := by
  refine sum_congr rfl fun x _ => ?_
  simp only [theta_T C.evenMod,prod_mul_distrib,← exp_sum,← sum_div,← Finset.mul_sum]
  obtain ⟨m,hm⟩ := C.even x.val x.property
  have hm' := congrArg (Int.cast : ℤ → ℂ) hm
  push_cast at hm'
  rw [hm',show π*I*(2*M*m)/M = (m:ℂ)*(2*π*I) by
    field_simp [show (M:ℂ) ≠ 0 by exact_mod_cast (NeZero.ne M)],exp_int_mul_two_pi_mul_I,one_mul]

theorem codeTheta_S (hk : 4 ∣ k) (z : ℍ) :
    codeTheta C (ModularGroup.S • z) = (z:ℂ)^k * codeTheta C z := by
  have h : codeTheta C (ModularGroup.S • z) =
      factor M z ^ (2*k) * enumerator C (fourier (theta z)) := by
    unfold codeTheta enumerator
    rw [Finset.mul_sum]
    simp only [theta_S,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  have hi : (-I)^k = 1 := by
    obtain ⟨r,rfl⟩ := hk
    rw [pow_mul,show (-I)^4 = 1 by rw [Even.neg_pow (by decide : Even 4),I_pow_four],one_pow]
  rw [h,macWilliams,code_card,Nat.cast_pow,pow_mul,factor_sq,← mul_assoc,← mul_pow,
    div_mul_cancel₀ _ (by exact_mod_cast (NeZero.ne M)),mul_pow,hi,one_mul]
  rfl

theorem codeTheta_diff : MDiff (codeTheta C) := by
  have he : codeTheta C = ∑ x : C.words, ∏ i, (fun z : ℍ => theta z (x.val i)) := by
    funext z
    simp [codeTheta,enumerator]
  rw [he]
  exact MDifferentiable.sum fun x _ => MDifferentiable.prod fun i _ => theta_diff _

theorem codeTheta_limit : Tendsto (codeTheta C) atImInfty (𝓝 1) := by
  let l := fun a : ZMod M => if a = 0 then (1:ℂ) else 0
  have he : (∑ x : C.words, ∏ i, l (x.val i)) = 1 := by
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [l]
    intro x _ hx
    have : ∃ i, x.val i ≠ 0 := by
      by_contra! h
      exact hx (Subtype.ext (funext h))
    obtain ⟨i,hi⟩ := this
    exact prod_eq_zero (mem_univ i) (by simp [l,hi])
  rw [← he]
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetProd _ fun i _ => theta_limit _

theorem codeTheta_eq_E (hk : k = 4 ∨ k = 8) (z : ℍ) :
    codeTheta C z = ModularForm.E (by omega : 3 ≤ k) z :=
  theta_eq_E hk _ (codeTheta_T C) (codeTheta_S C (by omega))
    (codeTheta_diff C) (codeTheta_limit C) z

end RamifiedSiegelSeries.Elliptic.Residue
