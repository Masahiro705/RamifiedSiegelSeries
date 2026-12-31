module

public import RamifiedSiegelSeries.GlobalThetaFourier
public import RamifiedSiegelSeries.GlobalThetaLattice
public import RamifiedSiegelSeries.GlobalThetaModular
public import RamifiedSiegelSeries.GlobalThetaExamples

/-! # Construction A theta series and their normalized Eisenstein series -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex UpperHalfPlane Finset Filter
open scoped Manifold Topology Classical

variable {k : ℕ} (C : TypeII k)

theorem codeTheta_T (z : ℍ) : codeTheta C (ModularGroup.T • z) = codeTheta C z := by
  have h (a : ZMod 2) : bit (ModularGroup.T • z) a = I^a.val * bit z a := by
    by_cases ha : a = 0
    · simp only [bit,ha,ite_true,ZMod.val_zero,pow_zero,one_mul,theta0_T]
    have hv : a.val = 1 := by
      have := (ZMod.val_eq_zero a).not.mpr ha
      have := a.val_lt
      omega
    simp only [bit,ha,hv,ite_false,pow_one,theta1_T]
  refine sum_congr rfl fun x _ => ?_
  simp only [h,prod_mul_distrib,prod_pow_eq_pow_sum]
  obtain ⟨m,hm⟩ := C.even x.val x.property
  unfold wt at hm
  rw [hm,pow_mul,I_pow_four,one_pow,one_mul]

theorem codeTheta_S_raw (z : ℍ) : codeTheta C (ModularGroup.S • z) =
    thetaFactor z ^ (2*k) * (2^k * codeTheta C z) := by
  have h (a : ZMod 2) : bit (ModularGroup.S • z) a = thetaFactor z * dualBit (bit z) a := by
    by_cases ha : a = 0 <;> simp only [dualBit_eq,bit,ha,ite_true,ite_false,one_ne_zero,theta0_S,theta1_S]
  have he := macWilliams C.code C.dual (bit z)
  rw [C.card,Nat.cast_pow,Nat.cast_ofNat] at he
  change _ = thetaFactor z ^ (2*k) * (2^k * enumerator C.code (bit z))
  rw [← he,enumerator,codeTheta,Finset.mul_sum]
  simp only [h,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem codeTheta_S (hk : 4 ∣ k) (z : ℍ) :
    codeTheta C (ModularGroup.S • z) = (z:ℂ)^k * codeTheta C z := by
  have hf : thetaFactor z ^ 2 = -I*(z:ℂ)/2 := by
    unfold thetaFactor
    rw [← Complex.cpow_mul_nat]
    norm_num
  have hi : (-I)^k = 1 := by
    obtain ⟨r,rfl⟩ := hk
    rw [pow_mul,show (-I)^4 = 1 by rw [Even.neg_pow (by decide : Even 4),I_pow_four],one_pow]
  rw [codeTheta_S_raw,pow_mul,hf,← mul_assoc,← mul_pow,div_mul_cancel₀ _ (by norm_num),
    mul_pow,hi,one_mul]

theorem codeTheta_diff : MDiff (codeTheta C) := by
  have h (a : ZMod 2) : MDiff (fun z : ℍ => bit z a) := by
    by_cases ha : a = 0
    · simpa [bit,ha] using mdifferentiable_theta0
    simpa [bit,ha] using mdifferentiable_theta1
  have he : codeTheta C = ∑ x : C.code, ∏ i, (fun z : ℍ => bit z (x.val i)) := by
    funext z
    simp [codeTheta]
  rw [he]
  exact MDifferentiable.sum fun x _ => MDifferentiable.prod fun i _ => h _

theorem codeTheta_limit : Tendsto (codeTheta C) atImInfty (𝓝 1) := by
  let l := fun a : ZMod 2 => if a = 0 then (1:ℂ) else 0
  have h (a : ZMod 2) : Tendsto (fun z => bit z a) atImInfty (𝓝 (l a)) := by
    by_cases ha : a = 0
    · simpa [bit,ha,l] using tendsto_theta0
    simpa [bit,ha,l] using tendsto_theta1
  have he : (∑ x : C.code, ∏ i, l (x.val i)) = 1 := by
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [l]
    intro x _ hx
    have : ∃ i, x.val i ≠ 0 := by
      by_contra! h
      exact hx (Subtype.ext (funext h))
    obtain ⟨i,hi⟩ := this
    exact prod_eq_zero (mem_univ i) (by simp [l,hi])
  rw [← he]
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetProd _ fun i _ => h _

theorem codeTheta_eq_E (hk : k = 4 ∨ k = 8) (z : ℍ) :
    codeTheta C z = ModularForm.E (by omega : 3 ≤ k) z :=
  theta_eq_E hk _ (codeTheta_T C) (codeTheta_S C (by omega))
    (codeTheta_diff C) (codeTheta_limit C) z

theorem latticeTheta_eq_E (hk : k = 4 ∨ k = 8) (z : ℍ) :
    HasSum (fun v : CodeLattice C => latticeTerm z v.val)
      (ModularForm.E (by omega : 3 ≤ k) z) :=
  codeTheta_eq_E C hk z ▸ hasSum_codeTheta C z

theorem theta_rank_sixteen (z : ℍ) :
    (∑' v : CodeLattice hamming8Pair, latticeTerm z v.val) =
      ∑' v : CodeLattice d16Code, latticeTerm z v.val :=
  (latticeTheta_eq_E hamming8Pair (Or.inr rfl) z).tsum_eq.trans
    (latticeTheta_eq_E d16Code (Or.inr rfl) z).tsum_eq.symm

end RamifiedSiegelSeries.Elliptic
