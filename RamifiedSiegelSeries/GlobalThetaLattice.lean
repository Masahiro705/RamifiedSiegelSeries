module

public import RamifiedSiegelSeries.GlobalThetaPair
public import RamifiedSiegelSeries.GlobalThetaCode

/-!
# Construction A as a convergent lattice sum

The inverse image of the binary code in the integer lattice is scaled
by 1/√2, hence the factor 1/2 in the exponential. We split the lattice
into the code cosets and sum independently in each coordinate.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex Filter
open scoped UpperHalfPlane Real Classical

variable {k d : ℕ}

def bit (z : ℍ) (a : ZMod 2) := if a = 0 then theta0 z else theta1 z

def codeTheta (C : TypeII k) (z : ℍ) := ∑ x : C.code, ∏ i, bit z (x.val i)

abbrev CodeLattice (C : TypeII k) := {v : Fin (2*k) → ℤ // (fun i => (v i : ZMod 2)) ∈ C.code}

def latticeTerm (z : ℍ) (v : Fin d → ℤ) :=
  exp (π * I * (∑ i, (v i : ℂ)^2) * (z:ℂ) / 2)

theorem hasSum_bit (z : ℍ) (a : ZMod 2) :
    HasSum (fun m : ℤ => thetaTerm z (2*m+a.val)) (bit z a) := by
  have hs := (hasSum_thetaTerm z).summable.comp_injective
    (i := fun m : ℤ => 2*m+a.val) (by intro x y h; dsimp only at h; omega)
  refine (show (∑' m : ℤ, thetaTerm z (2*m+a.val)) = bit z a from ?_) ▸ hs.hasSum
  by_cases h : a = 0
  · subst a
    simp [thetaTerm,bit,theta0_eq_tsum]
  have ha : a.val = 1 := by
    have := (ZMod.val_eq_zero a).not.mpr h
    have := a.val_lt
    omega
  simp [thetaTerm,bit,h,ha,theta1_eq_tsum]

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

theorem latticeTerm_prod (z : ℍ) (v : Fin d → ℤ) :
    latticeTerm z v = ∏ i, thetaTerm z (v i) := by
  unfold latticeTerm thetaTerm
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div,Complex.exp_sum]

def liftWord (x : Word d) (m : Fin d → ℤ) : Fin d → ℤ := fun i => 2*m i+(x i).val

theorem liftWord_mod (x : Word d) (m : Fin d → ℤ) :
    (fun i => (liftWord x m i : ZMod 2)) = x := by
  funext i
  have hz : (2 : ZMod 2) = 0 := by decide
  simp [liftWord,hz,ZMod.natCast_val]

theorem hasSum_word (z : ℍ) (x : Word d) :
    HasSum (fun m : Fin d → ℤ => latticeTerm z (liftWord x m)) (∏ i, bit z (x i)) := by
  simp_rw [latticeTerm_prod]
  exact hasSum_coordinates (fun i m => thetaTerm z (2*m+(x i).val))
    (fun i => bit z (x i)) (fun i => hasSum_bit z (x i))

def latticeEquiv (C : TypeII k) : (C.code × (Fin (2*k) → ℤ)) ≃ CodeLattice C where
  toFun := fun y => ⟨liftWord y.1.val y.2,by rw [liftWord_mod];exact y.1.property⟩
  invFun := fun v => (⟨fun i => (v.val i : ZMod 2),v.property⟩,fun i => v.val i / 2)
  left_inv := by
    rintro ⟨x,m⟩
    apply Prod.ext
    · exact Subtype.ext (liftWord_mod _ _)
    funext i
    change (2*m i+(x.val i).val)/2 = m i
    have := (x.val i).val_lt
    omega
  right_inv := by
    intro v
    apply Subtype.ext
    funext i
    change 2*(v.val i / 2)+((v.val i : ZMod 2).val : ℤ) = v.val i
    rw [ZMod.val_intCast]
    norm_num
    omega

theorem hasSum_codeTheta (C : TypeII k) (z : ℍ) :
    HasSum (fun v : CodeLattice C => latticeTerm z v.val) (codeTheta C z) := by
  let f := fun v : Fin (2*k) → ℤ => latticeTerm z v
  have hs : Summable f := by
    simp only [f,latticeTerm_prod]
    exact (hasSum_coordinates (fun _ => thetaTerm z)
      (fun _ => jacobiTheta ((z:ℂ)/2)) (fun _ => hasSum_thetaTerm z)).summable
  have h := (hs.comp_injective (Subtype.val_injective (p := fun v : Fin (2*k) → ℤ =>
      (fun i => (v i : ZMod 2)) ∈ C.code))).comp_injective (latticeEquiv C).injective
  have ha := h.tsum_prod
  rw [tsum_fintype (β := ↥C.code)] at ha
  rw [← (latticeEquiv C).hasSum_iff]
  have he : (∑' y, f ((latticeEquiv C y).val)) = codeTheta C z :=
    ha.trans (Finset.sum_congr rfl (fun x _ => (hasSum_word z x.val).tsum_eq))
  rw [← he]
  exact h.hasSum

theorem codeTheta_eq_tsum (C : TypeII k) (z : ℍ) :
    codeTheta C z = ∑' v : CodeLattice C, latticeTerm z v.val :=
  (hasSum_codeTheta C z).tsum_eq.symm

end RamifiedSiegelSeries.Elliptic
