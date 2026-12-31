module

public import RamifiedSiegelSeries.ThetaResidueCode

/-! # Convergence and coset decomposition of a Construction A theta series -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.Residue
open Complex
open scoped UpperHalfPlane Real Classical

variable {M d k : ℕ} [NeZero M]

def reduce (M : ℕ) (v : Fin d → ℤ) : Fin d → ZMod M := fun i => (v i : ZMod M)

def lift (x : Fin d → ZMod M) (m : Fin d → ℤ) : Fin d → ℤ :=
  fun i => joinDigit M (x i,m i)

theorem reduce_lift (x : Fin d → ZMod M) (m : Fin d → ℤ) : reduce M (lift x m) = x :=
  funext fun _ => joinDigit_cast M _ _

def vectorTerm (M : ℕ) (z : ℍ) (v : Fin d → ℤ) :=
  exp (π * I * (∑ i, (v i : ℂ)^2) * (z:ℂ) / M)

omit [NeZero M] in
theorem vectorTerm_prod (z : ℍ) (v : Fin d → ℤ) :
    vectorTerm M z v = ∏ i, term M z (v i) := by
  unfold vectorTerm term
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div,Complex.exp_sum]

private theorem hasSum_coordinates (f : Fin d → ℤ → ℂ) (s : Fin d → ℂ)
    (h : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun v : Fin d → ℤ => ∏ i, f i (v i)) (∏ i, s i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h0 := h 0
    have h1 := ih (fun i => f i.succ) (fun i => s i.succ) (fun i => h i.succ)
    have hprod := h0.mul h1 (h0.summable.norm.mul_norm h1.summable.norm).of_norm
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).hasSum_iff]
    simpa only [Function.comp_def,Fin.prod_univ_succ,Fin.consEquiv,Equiv.coe_fn_mk,
      Fin.cons_zero,Fin.cons_succ] using hprod


theorem hasSum_word (z : ℍ) (x : Fin d → ZMod M) :
    HasSum (fun m : Fin d → ℤ => vectorTerm M z (lift x m)) (∏ i, theta z (x i)) := by
  simp_rw [vectorTerm_prod]
  exact hasSum_coordinates (fun i m => term M z (joinDigit M (x i,m)))
    (fun i => theta z (x i)) (fun i => hasSum_theta z (x i))

variable (C : Code M k)

abbrev Vectors := {v : Fin (2*k) → ℤ // reduce M v ∈ C.words}

def latticeEquiv : (C.words × (Fin (2*k) → ℤ)) ≃ Vectors C where
  toFun := fun y => ⟨lift y.1.val y.2,by rw [reduce_lift];exact y.1.property⟩
  invFun := fun v => (⟨reduce M v.val,v.property⟩,fun i =>
    ((Equiv.ofBijective _ (joinDigit_bijective M)).symm (v.val i)).2)
  left_inv := by
    rintro ⟨x,m⟩
    apply Prod.ext
    · exact Subtype.ext (reduce_lift _ _)
    funext i
    exact congrArg Prod.snd ((Equiv.ofBijective _ (joinDigit_bijective M)).symm_apply_apply
      (x.val i,m i))
  right_inv := by
    intro v
    apply Subtype.ext
    funext i
    let e := Equiv.ofBijective _ (joinDigit_bijective M)
    have h : joinDigit M ((e.symm (v.val i)).1,(e.symm (v.val i)).2) = v.val i :=
      e.apply_symm_apply _
    have h' := congrArg (fun m : ℤ => (m : ZMod M)) h
    rw [joinDigit_cast] at h'
    rw [h'] at h
    exact h

theorem hasSum_codeTheta (z : ℍ) :
    HasSum (fun v : Vectors C => vectorTerm M z v.val) (codeTheta C z) := by
  let f := fun v : Fin (2*k) → ℤ => vectorTerm M z v
  have hs : Summable f := by
    simp only [f,vectorTerm_prod]
    exact (hasSum_coordinates (fun _ => term M z)
      (fun _ => jacobiTheta ((z:ℂ)/M)) (fun _ => hasSum_term z)).summable
  have h := (hs.comp_injective (Subtype.val_injective (p := fun v : Fin (2*k) → ℤ =>
      reduce M v ∈ C.words))).comp_injective (latticeEquiv C).injective
  have ha := h.tsum_prod
  rw [tsum_fintype (β := ↥C.words)] at ha
  rw [← (latticeEquiv C).hasSum_iff]
  have he : (∑' y, f ((latticeEquiv C y).val)) = codeTheta C z :=
    ha.trans (Finset.sum_congr rfl (fun x _ => (hasSum_word z x.val).tsum_eq))
  rw [← he]
  exact h.hasSum

theorem latticeTheta_eq_E (hk : k = 4 ∨ k = 8) (z : ℍ) :
    HasSum (fun v : Vectors C => vectorTerm M z v.val)
      (ModularForm.E (by omega : 3 ≤ k) z) :=
  codeTheta_eq_E C hk z ▸ hasSum_codeTheta C z

end RamifiedSiegelSeries.Elliptic.Residue
