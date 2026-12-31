module

public import RamifiedSiegelSeries.GlobalTheta

/-!
# Representation numbers in ranks eight and sixteen

The integer model is scaled by 1/√2. Squared length 2m in the
unimodular lattice therefore corresponds to a sum of 4m squares.
We regroup the absolutely convergent lattice sum by these finite
fibers before using uniqueness of the q-expansion.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open UpperHalfPlane ModularForm Finset
open scoped Classical Real

variable {k : ℕ} (C : TypeII k)

/-- The unscaled squared length in integral coordinates. -/
def squareSum (v : CodeLattice C) := ∑ i, (v.val i).natAbs ^ 2

def degree (v : CodeLattice C) := squareSum C v / 4

private theorem sq_mod_four (a : ℤ) :
    ((a.natAbs^2 : ℕ) : ZMod 4) = (((a:ZMod 2).val : ℕ) : ZMod 4) := by
  have hz : (4:ℕ) ∣ a.natAbs^2 - (a:ZMod 2).val := by
    have ha := ZMod.val_intCast (n := 2) a
    have hp : (a:ZMod 2).val = a.natAbs % 2 := by omega
    rw [hp]
    generalize a.natAbs = n
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2*m ∨ n = 2*m+1 := ⟨n/2,by omega⟩
    rcases hm with rfl|rfl
    · rw [show 2*m%2=0 by omega, Nat.sub_zero,mul_pow]
      exact dvd_mul_right _ _
    · rw [show (2*m+1)%2=1 by omega,show (2*m+1)^2=4*(m^2+m)+1 by ring,
        Nat.add_sub_cancel]
      exact dvd_mul_right _ _
  have hle : (a:ZMod 2).val ≤ a.natAbs^2 := by
    have := ZMod.val_intCast (n := 2) a
    exact le_trans (show (a:ZMod 2).val ≤ a.natAbs by omega)
      (Nat.le_self_pow (by decide) _)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle,sub_eq_zero] at hz
  exact hz

theorem squareSum_eq (v : CodeLattice C) : squareSum C v = 4 * degree C v := by
  have hv := C.even _ v.property
  rw [← ZMod.natCast_eq_zero_iff,wt,Nat.cast_sum] at hv
  symm
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff,squareSum,Nat.cast_sum]
  simp_rw [sq_mod_four]
  exact hv

theorem latticeTerm_eq_qParam (v : CodeLattice C) (z : ℍ) :
    latticeTerm z v.val = Function.Periodic.qParam 1 z ^ degree C v := by
  have h1 : ∑ i, (v.val i)^2 = (4:ℤ) * degree C v := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (squareSum_eq C v)
    simpa [squareSum,Int.natAbs_sq] using h
  have h2 : ∑ i, (v.val i:ℂ)^2 = (4:ℂ) * degree C v := by exact_mod_cast h1
  rw [latticeTerm,h2,Function.Periodic.qParam,← Complex.exp_natCast_mul]
  congr 1
  simp
  ring

abbrev shell (m : ℕ) := {v : CodeLattice C // squareSum C v = 4*m}

def degreeFiber (m : ℕ) : {v : CodeLattice C // degree C v = m} ≃ shell C m :=
  Equiv.subtypeEquivRight fun v => by rw [squareSum_eq]; omega

theorem finite_shell (m : ℕ) : Finite (shell C m) := by
  by_contra! h
  have : Infinite (shell C m) := h
  let q := Function.Periodic.qParam 1 (UpperHalfPlane.I:ℂ)
  have hs := (hasSum_codeTheta C .I).summable.subtype (fun v => squareSum C v = 4*m)
  have he : Summable (fun _ : shell C m => q ^ m) := by
    apply hs.congr
    intro v
    have hv := v.property
    rw [squareSum_eq] at hv
    exact (latticeTerm_eq_qParam C v.val .I).trans (by rw [show degree C v.val = m by omega])
  exact pow_ne_zero m (Function.Periodic.qParam_ne_zero _) ((summable_const_iff _).mp he)

def representationNumber (m : ℕ) : ℕ := Nat.card (shell C m)

theorem hasSum_by_length (z : ℍ) :
    HasSum (fun m => (representationNumber C m : ℂ) • Function.Periodic.qParam 1 z ^ m)
      (codeTheta C z) := by
  have h := (Equiv.sigmaFiberEquiv (degree C)).hasSum_iff.mpr (hasSum_codeTheta C z)
  apply h.sigma
  intro m
  have := finite_shell C m
  have := Finite.of_equiv _ (degreeFiber C m).symm
  rw [representationNumber,← Nat.card_congr (degreeFiber C m),smul_eq_mul,← nsmul_eq_mul,
    ← tsum_const]
  let _ := Fintype.ofFinite {v : CodeLattice C // degree C v = m}
  rw [tsum_fintype]
  apply (hasSum_fintype _).congr_fun
  intro v
  exact (latticeTerm_eq_qParam C v.val z).trans (by rw [v.property])

theorem representationNumber_eq_coeff (hk : k = 4 ∨ k = 8) (m : ℕ) :
    (representationNumber C m : ℂ) = (qExpansion 1 (E (by omega : 3 ≤ k))).coeff m := by
  refine ModularFormClass.qExpansion_coeff_unique (f := E (by omega : 3 ≤ k))
    (c := fun j => (representationNumber C j : ℂ)) one_pos one_mem_strictPeriods_SL ?_ m
  intro z
  rw [← codeTheta_eq_E C hk z]
  exact hasSum_by_length C z


theorem representationNumber_zero (hk : k = 4 ∨ k = 8) : representationNumber C 0 = 1 := by
  have h := representationNumber_eq_coeff C hk 0
  rw [EisensteinSeries.E_qExpansion_coeff_zero _ (by rcases hk with rfl|rfl <;> norm_num)] at h
  exact_mod_cast h

theorem representationNumber_eight (D : TypeII 4) {m : ℕ} (hm : m ≠ 0) :
    representationNumber D m = 240 * ArithmeticFunction.sigma 3 m := by
  have h := representationNumber_eq_coeff D (Or.inl rfl) m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2,rfl⟩] at h
  norm_num [hm] at h
  exact_mod_cast h

private theorem bernoulliEight : bernoulli 8 = -30⁻¹ := by
  have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  rw [bernoulli,bernoulli'_def]
  norm_num [sum_range_succ,h7,show Nat.choose 8 2 = 28 by decide,
    show Nat.choose 8 4 = 70 by decide,show Nat.choose 8 6 = 28 by decide]

theorem representationNumber_sixteen (D : TypeII 8) {m : ℕ} (hm : m ≠ 0) :
    representationNumber D m = 480 * ArithmeticFunction.sigma 7 m := by
  have h := representationNumber_eq_coeff D (Or.inr rfl) m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨4,rfl⟩] at h
  norm_num [hm,bernoulliEight] at h
  exact_mod_cast h

end RamifiedSiegelSeries.Elliptic
