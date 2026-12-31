module

public import RamifiedSiegelSeries.ThetaFiniteness

/-!
# Rational frames and reconstruction over characteristic-zero fields

We use integral frames to construct the rational vectors representing
the coordinate functionals of a lattice basis. The reconstruction
identity is stable under change of the ground field.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.EvenUnimodular
open Finset
open scoped Classical

variable {k : ℕ} (D : AddSubgroup (RationalSpace k))

def Full : Prop := ∃ n : ℕ, n ≠ 0 ∧ ∀ i : Fin (2*k), n • axis i ∈ D

def Integral : Prop := ∀ x ∈ D, ∀ y ∈ D, ∃ n : ℤ, rationalPair x y = n

structure FrameData where
  n : ℕ
  ne : n ≠ 0
  mem : ∀ i : Fin (2*k), n • axis i ∈ D
  integral : Integral D

variable (L : EvenUnimodular k)

def data : FrameData L.points where
  n := L.denom
  ne := NeZero.ne _
  mem := L.axis_mem
  integral := fun _ hx _ hy => (L.dual _).mp hy _ hx

namespace FrameData
variable {D} (F : FrameData D)

def v (i : Fin (2*k)) : D := ⟨F.n • axis i,F.mem i⟩

theorem v_apply (i j : Fin (2*k)) :
    (F.v i).val j = if j = i then (F.n:ℚ) else 0 := by
  simp [v,axis,Pi.single_apply]

theorem exists_coord (x : D) (i : Fin (2*k)) :
    ∃ m : ℤ, F.n * x.val i = (m:ℚ) := by
  obtain ⟨m,hm⟩ := F.integral _ (F.v i).property _ x.property
  exact ⟨m,by simpa [rationalPair,v_apply,ite_mul] using hm⟩

def coord (x : D) (i : Fin (2*k)) := (F.exists_coord x i).choose

theorem coord_eq (x : D) (i : Fin (2*k)) :
    (F.coord x i:ℚ) = F.n * x.val i := (F.exists_coord x i).choose_spec.symm

def coordMap : D →ₗ[ℤ] (Fin (2*k) → ℤ) :=
  AddMonoidHom.toIntLinearMap {
    toFun := F.coord
    map_zero' := by
      funext i
      apply Int.cast_injective (α := ℚ)
      simp [coord_eq]
    map_add' := by
      intro x y
      funext i
      apply Int.cast_injective (α := ℚ)
      simp [coord_eq,mul_add] }

theorem coordMap_inj : Function.Injective F.coordMap := by
  intro x y h
  apply Subtype.ext
  funext i
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr F.ne : (F.n:ℚ) ≠ 0)
  rw [← coord_eq,← coord_eq]
  exact congrArg Int.cast (congrFun h i)

def basis : Module.Basis (Fin (Module.finrank ℤ D)) ℤ D := by
  letI : Module.Finite ℤ D := Module.Finite.of_injective _ F.coordMap_inj
  exact Module.finBasis ℤ D

def dual (i : Fin (Module.finrank ℤ D)) : RationalSpace k :=
  fun j => (F.basis.equivFun (F.v j) i:ℚ) / F.n

theorem scaled_sum (x : D) :
    ∑ j, F.coord x j • F.v j = ((F.n:ℤ)^2) • x := by
  apply Subtype.ext
  funext i
  simp only [AddSubmonoidClass.coe_finsetSum,AddSubgroup.coe_zsmul,Finset.sum_apply,Pi.smul_apply]
  simp [v_apply,zsmul_eq_mul,coord_eq]
  ring

theorem dual_apply (x : D) (i : Fin (Module.finrank ℤ D)) :
    rationalPair x.val (F.dual i) = (F.basis.equivFun x i:ℚ) := by
  have h := congrArg (fun y => F.basis.equivFun y i) (F.scaled_sum x)
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  have hh := congrArg (Int.cast : ℤ → ℚ) h
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,coord_eq] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr F.ne : (F.n:ℚ) ≠ 0))
  rw [← hh,rationalPair,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [dual]
  field_simp [show (F.n:ℚ) ≠ 0 from Nat.cast_ne_zero.mpr F.ne]

theorem dual_identity (i j : Fin (2*k)) :
    ∑ a, F.dual a i * (F.basis a).val j = if j = i then (1:ℚ) else 0 := by
  have h := congrArg (fun y : D => y.val j) (F.basis.sum_equivFun (F.v i))
  simp only [AddSubmonoidClass.coe_finsetSum,AddSubgroup.coe_zsmul,Finset.sum_apply,Pi.smul_apply,v_apply] at h
  simp only [zsmul_eq_mul] at h
  simp only [dual,div_mul_eq_mul_div,← Finset.sum_div,h]
  split
  · exact div_self (Nat.cast_ne_zero.mpr F.ne)
  exact zero_div _

theorem reconstruct {K : Type*} [Field K] [CharZero K] (y : Fin (2*k) → K) (j : Fin (2*k)) :
    ∑ a, (∑ i, y i * (F.dual a i:K)) * ((F.basis a).val j:K) = y j := by
  simp only [Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  have hd (i) : ∑ a, (F.dual a i:K) * ((F.basis a).val j:K) = if j = i then 1 else 0 := by
    have h := congrArg (Rat.cast : ℚ → K) (F.dual_identity i j)
    push_cast at h
    split <;> rename_i hji <;> simpa [hji] using h
  have he (i) : ∑ a, y i * ((F.dual a i:K) * ((F.basis a).val j:K)) = if j = i then y i else 0 := by
    rw [← Finset.mul_sum,hd]
    simp [mul_ite]
  simp_rw [he]
  simp

theorem dual_mem (i : Fin (Module.finrank ℤ L.points)) : L.data.dual i ∈ L.points :=
  (L.dual _).mpr fun x hx => ⟨_,L.data.dual_apply ⟨x,hx⟩ i⟩

end FrameData
end RamifiedSiegelSeries.Elliptic.EvenUnimodular
