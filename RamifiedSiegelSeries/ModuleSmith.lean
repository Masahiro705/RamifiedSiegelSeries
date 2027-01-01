module
public import RamifiedSiegelSeries.ModuleExplicit
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-! # Smith coordinates by an involution
For each pair i < n-i use a determinant -1 involution. Its off-diagonal
entries vanish modulo T^n and its diagonal entries vanish modulo W₀.
-/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule.Explicit
open Polynomial Finset Module
abbrev VecA (n : ℕ) := Idx n → ParamRing
abbrev Ambient (n : ℕ) := degreeLE ParamRing (n : WithBot ℕ)

variable {n : ℕ} {z ε : ℂ}

def d (z : ℂ) (n : ℕ) (i : Idx n) : ParamRing := X^i.val * W z n i.rev

theorem d_formula (z : ℂ) (n : ℕ) (i : Idx n) :
    d z n i = X^i.val * ∏ r ∈ (range n).filter
      (fun r => 0 < 2*r ∧ 2*r < n ∧ n+1-2*r ≤ i.val), (X^2 - C ((z^(2*r))⁻¹)) := by
  have h : walls n i.rev = (range n).filter
      (fun r => 0 < 2*r ∧ 2*r < n ∧ n+1-2*r ≤ i.val) := by
    ext r
    rw [mem_walls,Fin.val_rev,mem_filter,mem_range]
    omega
  unfold d W
  rw [h]
  congr 1
  apply prod_congr rfl
  intro r _
  rw [factor,inv_pow,← pow_mul,Nat.mul_comm r]

theorem d_monic (z : ℂ) (n : ℕ) (i : Idx n) : (d z n i).Monic :=
  (monic_X_pow _).mul (monic_prod_of_monic _ _ fun _ _ => monic_X_pow_sub_C _ (by decide))

theorem d_chain (z : ℂ) (n : ℕ) (i j : Idx n) (h : i ≤ j) : d z n i ∣ d z n j := by
  apply mul_dvd_mul (pow_dvd_pow _ (Fin.le_def.mp h))
  apply W_dvd
  rw [Fin.val_rev,Fin.val_rev]
  have := Fin.le_def.mp h
  omega

def Qbasis (z ε : ℂ) (n : ℕ) : Basis (Idx n) ParamRing (Ambient n) :=
  (Basis.span (frame_independent z ε n)).map (LinearEquiv.ofEq _ _ (frame_span z ε n))

theorem Qbasis_apply (z ε : ℂ) (n : ℕ) (i : Idx n) :
    (Qbasis z ε n i : Bivar) = frame z ε n i := by
  rw [Qbasis,Basis.map_apply,Basis.span_apply]
  rfl

theorem frame_repr (z ε : ℂ) (n : ℕ) (x : VecA n) :
    ((Qbasis z ε n).equivFun.symm x : Bivar) = ∑ i, x i • frame z ε n i := by
  rw [Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Qbasis_apply]

theorem weighted_iff (z ε : ℂ) (n : ℕ) (x : VecA n) :
    ((Qbasis z ε n).equivFun.symm x : Bivar) ∈ Submodule.span ParamRing (Set.range (b z ε n)) ↔
      ∀ i : Idx n, weight z n i ∣ x i := by
  rw [frame_repr,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,hc⟩
    have he : (fun i : Idx n => weight z n i * c i) = x := by
      apply (frame_independent z ε n).fintypeLinearCombination_injective
      rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply,← hc]
      refine sum_congr rfl fun i _ => ?_
      rw [b,← mul_smul,mul_comm]
      rfl
    exact fun i => ⟨c i,(congrFun he i).symm⟩
  · intro h
    choose c hc using h
    refine ⟨c,sum_congr rfl fun i _ => ?_⟩
    rw [b,← mul_smul,hc,mul_comm]
    rfl

def reflect (p : ParamRing) (x : VecA n) (i : Idx n) : ParamRing :=
  if i < i.rev then (1-p^2)*x i + p*x i.rev
  else if i.rev < i then (p^2-1)*x i + (p*(2-p^2))*x i.rev
  else x i

theorem reflect_twice (p : ParamRing) (x : VecA n) : reflect p (reflect p x) = x := by
  funext i
  rcases lt_trichotomy i i.rev with h|h|h
  · simp only [reflect,Fin.rev_rev,ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
    ring
  · have h₁ : ¬i < i.rev := not_lt.mpr h.ge
    have h₂ : ¬i.rev < i := not_lt.mpr h.le
    simp only [reflect,ite_eq_right h₁,ite_eq_right h₂]
  · simp only [reflect,Fin.rev_rev,ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
    ring

def reflection (n : ℕ) (p : ParamRing) : VecA n ≃ₗ[ParamRing] VecA n where
  toFun := reflect p
  invFun := reflect p
  left_inv := reflect_twice p
  right_inv := reflect_twice p
  map_add' x y := by
    funext i
    simp only [reflect,Pi.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    funext i
    simp only [reflect,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

theorem exists_switch (hz : z ≠ 0) (n : ℕ) :
    ∃ p : ParamRing, X^n ∣ p ∧ W z n 0 ∣ 1-p^2 := by
  obtain ⟨a,c,h⟩ := origin_coprime hz n n 0
  refine ⟨a*X^n,dvd_mul_left _ _,c*(1+a*X^n),?_⟩
  calc
    _ = (1-a*X^n)*(1+a*X^n) := by ring
    _ = _ := by rw [show 1-a*X^n = c*W z n 0 from sub_eq_iff_eq_add.mpr (by rw [add_comm,h])]; ring

private theorem reflect_origin {p : ParamRing} (hp : X^n ∣ p) (x : VecA n)
    (i : Idx n) (h : X^i.val ∣ x i) : X^i.val ∣ reflect p x i := by
  have hi := (pow_dvd_pow X (Nat.le_of_lt_succ i.isLt)).trans hp
  unfold reflect
  split_ifs
  · exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hi _)
  · exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hi _) _)
  · exact h

private theorem reflect_wall {p : ParamRing} (hp : W z n 0 ∣ 1-p^2) (x : VecA n)
    (i : Idx n) (j : ℕ) (h : W z n j ∣ x i.rev) : W z n j ∣ reflect p x i := by
  have hi := (W_dvd z n (Nat.zero_le j)).trans hp
  unfold reflect
  split_ifs with h₁ h₂
  · exact dvd_add (dvd_mul_of_dvd_left hi _) (dvd_mul_of_dvd_right h _)
  · have hi' : W z n j ∣ p^2-1 := by rw [← neg_sub]; exact dvd_neg.mpr hi
    exact dvd_add (dvd_mul_of_dvd_left hi' _) (dvd_mul_of_dvd_right h _)
  · rwa [le_antisymm (le_of_not_gt h₁) (le_of_not_gt h₂)] at h

theorem reflect_iff (hz : z ≠ 0) {p : ParamRing} (hp : X^n ∣ p)
    (hw : W z n 0 ∣ 1-p^2) (x : VecA n) :
    (∀ i : Idx n, weight z n i ∣ reflect p x i) ↔ ∀ i, d z n i ∣ x i := by
  constructor
  · intro h i
    rw [← reflect_twice p x]
    exact (origin_coprime hz _ _ _).mul_dvd
      (reflect_origin hp _ i (dvd_of_mul_right_dvd (h i)))
      (reflect_wall hw _ i _ (dvd_of_mul_left_dvd (h i.rev)))
  · intro h i
    apply (origin_coprime hz _ _ _).mul_dvd
    · exact reflect_origin hp _ i (dvd_of_mul_right_dvd (h i))
    · apply reflect_wall hw
      have ht := dvd_of_mul_left_dvd (h i.rev)
      rwa [Fin.rev_rev] at ht

end RamifiedSiegelSeries.Local.SiegelModule.Explicit

namespace RamifiedSiegelSeries.Local.SiegelModule.Datum
open Explicit Polynomial Module
variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsDomain O]
  [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} [Finite (Level π 1)]
  [MeasurableSpace F] [MeasurableAdd₂ F] (D : Datum π F)

theorem smith_coordinates (n : ℕ) :
    ∃ E : VecA n ≃ₗ[ParamRing] Ambient n, ∀ x,
      (E x : Bivar) ∈ D.seriesModule n ↔ ∀ i, d (q π) n i ∣ x i := by
  obtain ⟨p,hp,hw⟩ := exists_switch (q_ne π) n
  refine ⟨(reflection n p).trans (Qbasis (q π) (D.ω (-1)) n).equivFun.symm,fun x => ?_⟩
  rw [← D.basis_span,LinearEquiv.trans_apply,weighted_iff]
  exact reflect_iff (q_ne π) hp hw x

/-- Two invertible changes of coordinates diagonalize the actual inclusion. -/
theorem smith_normal_form (n : ℕ) :
    ∃ (E : VecA n ≃ₗ[ParamRing] Ambient n) (B : VecA n ≃ₗ[ParamRing] D.seriesModule n),
      (∀ x, (B x : Bivar) = (E (fun i => d (q π) n i * x i) : Bivar)) ∧
      (∀ i, (d (q π) n i).Monic) ∧
      ∀ i j, i ≤ j → d (q π) n i ∣ d (q π) n j := by
  obtain ⟨E,hE⟩ := D.smith_coordinates n
  let L : VecA n →ₗ[ParamRing] VecA n :=
    { toFun := fun x i => d (q π) n i * x i
      map_add' := by intro x y; funext i; simp [mul_add]
      map_smul' := by intro a x; funext i; simp [mul_left_comm] }
  let B : VecA n →ₗ[ParamRing] D.seriesModule n :=
    LinearMap.codRestrict _ ((Ambient n).subtype.comp (E.toLinearMap.comp L))
      (fun x => (hE (L x)).mpr fun i => dvd_mul_right _ _)
  have bij : Function.Bijective B := by
    constructor
    · intro x y h
      have he : L x = L y := E.injective (Subtype.ext (congrArg (fun u : D.seriesModule n => u.val) h))
      funext i
      exact mul_left_cancel₀ (d_monic (q π) n i).ne_zero (congrFun he i)
    · intro y
      have hy : y.val ∈ Ambient n := mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp
        (((D.ramified_siegel_polynomial n _).mp y.property).1))
      obtain ⟨x,hx⟩ := E.surjective ⟨y.val,hy⟩
      have hd := (hE x).mp (by rw [hx]; exact y.property)
      choose c hc using hd
      have he : L c = x := funext fun i => (hc i).symm
      refine ⟨c,Subtype.ext ?_⟩
      change (E (L c) : Bivar) = y.val
      rw [he,hx]
  exact ⟨E,LinearEquiv.ofBijective B bij,fun _ => rfl,d_monic _ _,d_chain _ _⟩

abbrev inside (n : ℕ) : Submodule ParamRing (Ambient n) := (D.seriesModule n).comap (Ambient n).subtype

/-- A quotient is a product of the stated cyclic modules. -/
def CyclicDecomposition {M : Type*} [AddCommGroup M] [Module ParamRing M]
    (N : Submodule ParamRing M) {n : ℕ} (a : Idx n → ParamRing) : Prop :=
  Nonempty ((M ⧸ N) ≃ₗ[ParamRing] ((i : Idx n) → ParamRing ⧸ Ideal.span {a i}))

theorem cyclic_of_coordinates {M : Type*} [AddCommGroup M] [Module ParamRing M]
    (N : Submodule ParamRing M) {n : ℕ} (a : Idx n → ParamRing)
    (E : VecA n ≃ₗ[ParamRing] M) (hE : ∀ x, E x ∈ N ↔ ∀ i, a i ∣ x i) :
    CyclicDecomposition N a := by
  let I : Idx n → Ideal ParamRing := fun i => Ideal.span {a i}
  let L : M →ₗ[ParamRing] ((i : Idx n) → ParamRing ⧸ I i) :=
    LinearMap.pi fun i => (I i).mkQ.comp ((LinearMap.proj i).comp E.symm.toLinearMap)
  have hL : Function.Surjective L := by
    intro y
    choose x hx using fun i => Submodule.Quotient.mk_surjective (I i) (y i)
    refine ⟨E x,funext fun i => ?_⟩
    change (I i).mkQ (E.symm (E x) i) = y i
    rw [E.symm_apply_apply,Submodule.mkQ_apply,hx]
  have hk : N = LinearMap.ker L := by
    ext y
    obtain ⟨x,rfl⟩ := E.surjective y
    change E x ∈ N ↔ L (E x) = 0
    rw [hE,funext_iff]
    apply forall_congr'
    intro i
    change a i ∣ x i ↔ (I i).mkQ (E.symm (E x) i) = 0
    rw [E.symm_apply_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton.symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (L.quotKerEquivOfSurjective hL)⟩

/-- The submodule of ordinary Q-coordinates of the series. -/
abbrev inQ (n : ℕ) : Submodule ParamRing (VecA n) :=
  (D.inside n).comap (Qbasis (q π) (D.ω (-1)) n).equivFun.symm.toLinearMap

theorem smith_quotient (n : ℕ) : CyclicDecomposition (D.inQ n) (d (q π) n) := by
  obtain ⟨E,hE⟩ := D.smith_coordinates n
  apply cyclic_of_coordinates _ _ (E.trans (Qbasis (q π) (D.ω (-1)) n).equivFun)
  intro x
  change ((Qbasis (q π) (D.ω (-1)) n).equivFun.symm
    ((Qbasis (q π) (D.ω (-1)) n).equivFun (E x)) : Bivar) ∈ D.seriesModule n ↔ _
  rw [LinearEquiv.symm_apply_apply,hE]

end RamifiedSiegelSeries.Local.SiegelModule.Datum
