module
public import RamifiedSiegelSeries.ModuleSmith
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Specialization of the actual generating polynomials -/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule.Explicit
open Polynomial Finset Module

def specialize (x : ℂ) : Bivar →ₛₗ[evalRingHom x] ℂ[X] where
  toFun p := p.map (evalRingHom x)
  map_add' _ _ := Polynomial.map_add _
  map_smul' a _ := Polynomial.map_smul _ a

theorem span_specialize (x : ℂ) {s t : Set Bivar}
    (h : Submodule.span ParamRing s = Submodule.span ParamRing t) :
    Submodule.span ℂ (specialize x '' s) = Submodule.span ℂ (specialize x '' t) := by
  let _ : RingHomSurjective (evalRingHom x) := ⟨fun a => ⟨C a,eval_C⟩⟩
  rw [← Submodule.map_span,h,Submodule.map_span]

variable {z x : ℂ} {n r : ℕ}

theorem weight_nonzero (z x : ℂ) (n j : ℕ) :
    (weight z n j).eval x ≠ 0 ↔
    x^j ≠ 0 ∧ ∀ r ∈ walls n j, x^2 ≠ ((z^r)⁻¹)^2 := by
  rw [weight,eval_mul,eval_pow,eval_X,mul_ne_zero_iff,W,eval_prod,prod_ne_zero_iff]
  simp only [factor,eval_sub,eval_pow,eval_X,eval_C,sub_ne_zero]

theorem weight_zero_param (hz : z ≠ 0) (n j : ℕ) :
    (weight z n j).eval 0 ≠ 0 ↔ j = 0 := by
  rw [weight_nonzero]
  constructor
  · intro h
    by_contra hn
    exact h.1 (zero_pow hn)
  · rintro rfl
    refine ⟨by simp,?_⟩
    intro r _
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact Ne.symm (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hz)))

theorem weight_exceptional (hz : z ≠ 0) (hi : Function.Injective (fun i : ℕ => z^i))
    (_hr : 0 < r) (hn : 2*r < n) (hx : x = (z^r)⁻¹ ∨ x = -(z^r)⁻¹) (j : ℕ) :
    (weight z n j).eval x ≠ 0 ↔ 2*r ≤ j := by
  have hx' := sq_eq_sq_iff_eq_or_eq_neg.mpr hx
  have hx0 : x ≠ 0 := by
    rcases hx with rfl|rfl <;> simp [hz]
  rw [weight_nonzero]
  constructor
  · intro h
    by_contra! hlt
    exact h.2 r (mem_walls.mpr ⟨hlt,hn⟩) hx'
  · intro h
    refine ⟨pow_ne_zero _ hx0,?_⟩
    intro k hk he
    have e : r = k := distinct hi (hx'.symm.trans he)
    have := (mem_walls.mp hk).1
    omega

theorem weight_generic (hx : x ≠ 0)
    (h : ∀ r : ℕ, 0 < r → 2*r < n → x ≠ (z^r)⁻¹ ∧ x ≠ -(z^r)⁻¹) (j : ℕ) :
    (weight z n j).eval x ≠ 0 := by
  rw [weight_nonzero]
  refine ⟨pow_ne_zero _ hx,?_⟩
  intro r hr he
  obtain ⟨hj,hn⟩ := mem_walls.mp hr
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim (h r (by omega) hn).1 (h r (by omega) hn).2

end RamifiedSiegelSeries.Local.SiegelModule.Explicit

namespace RamifiedSiegelSeries.Local.SiegelModule.Datum
open Explicit Polynomial Module
variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsDomain O]
  [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} [Finite (Level π 1)]
  [MeasurableSpace F] [MeasurableAdd₂ F] (D : Datum π F)

/-- The complex span of P_B(x,Y) for all original nonsingular indices B. -/
def specializedSpan (n : ℕ) (x : ℂ) : Submodule ℂ ℂ[X] :=
  Submodule.span ℂ (Explicit.specialize x '' D.generators n)

theorem specialized_basis_span (n : ℕ) (x : ℂ) :
    D.specializedSpan n x =
      Submodule.span ℂ (Set.range fun i : Idx n =>
        (Explicit.weight (q π) n i).eval x • Q (q π) (D.ω (-1)) i) := by
  rw [specializedSpan,span_specialize x (D.basis_span n).symm,← Set.range_comp]
  congr 2
  funext i
  exact weighted_eval _ _ _ _ _

theorem specialized_active (n k : ℕ) (x : ℂ) (e : Fin k → Idx n)
    (he : Function.Injective e)
    (hs : ∀ i : Idx n, (Explicit.weight (q π) n i).eval x ≠ 0 ↔ i ∈ Set.range e) :
    D.specializedSpan n x =
      Submodule.span ℂ (Set.range fun j => Q (q π) (D.ω (-1)) (e j)) ∧
    finrank ℂ (D.specializedSpan n x) = k := by
  suffices h : D.specializedSpan n x =
      Submodule.span ℂ (Set.range fun j => Q (q π) (D.ω (-1)) (e j)) by
    refine ⟨h,?_⟩
    rw [h]
    exact (finrank_span_eq_card ((Q_independent (q π) (D.ω (-1)) n).comp e he)).trans
      (Fintype.card_fin k)
  rw [specialized_basis_span]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    simp only [SetLike.mem_coe]
    by_cases h : (Explicit.weight (q π) n i).eval x = 0
    · rw [h,zero_smul]; exact Submodule.zero_mem _
    obtain ⟨j,rfl⟩ := (hs i).mp h
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · rintro _ ⟨j,rfl⟩
    simp only [SetLike.mem_coe]
    have h := (hs (e j)).mpr (Set.mem_range_self j)
    have ht := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := fun i : Idx n =>
      (Explicit.weight (q π) n i).eval x • Q (q π) (D.ω (-1)) i) (e j))
    simpa only [inv_smul_smul₀ h] using
      Submodule.smul_mem _ ((Explicit.weight (q π) n (e j)).eval x)⁻¹ ht

theorem specialized_zero (n : ℕ) : finrank ℂ (D.specializedSpan n 0) = 1 := by
  let e : Fin 1 → Idx n := fun _ => 0
  refine (D.specialized_active n 1 0 e (fun _ _ _ => Subsingleton.elim _ _) ?_).2
  intro i
  rw [weight_zero_param (q_ne π)]
  constructor
  · intro h
    exact ⟨0,Fin.ext h.symm⟩
  · rintro ⟨j,rfl⟩
    rfl

theorem specialized_exceptional (n r : ℕ) (x : ℂ) (hr : 0 < r) (hn : 2*r < n)
    (hx : x = ((q π)^r)⁻¹ ∨ x = -((q π)^r)⁻¹) :
    finrank ℂ (D.specializedSpan n x) = n+1-2*r := by
  let e : Fin (n+1-2*r) → Idx n := fun j => ⟨j.val+2*r,by omega⟩
  have he : Function.Injective e := by
    intro i j h
    have h' : i.val+2*r = j.val+2*r := congrArg Fin.val h
    exact Fin.ext (by omega)
  refine (D.specialized_active _ _ _ e he ?_).2
  intro i
  rw [weight_exceptional (q_ne π) (q_inj D.hp) hr hn hx]
  constructor
  · intro h
    exact ⟨⟨i.val-2*r,by omega⟩,Fin.ext (Nat.sub_add_cancel h)⟩
  · rintro ⟨j,rfl⟩
    exact Nat.le_add_left _ _

theorem specialized_generic (n : ℕ) (x : ℂ) (hx : x ≠ 0)
    (h : ∀ r : ℕ, 0 < r → 2*r < n → x ≠ ((q π)^r)⁻¹ ∧ x ≠ -((q π)^r)⁻¹) :
    finrank ℂ (D.specializedSpan n x) = n+1 := by
  exact (D.specialized_active n (n+1) x id Function.injective_id
    (fun i => iff_of_true (weight_generic hx h i) ⟨i,rfl⟩)).2

end RamifiedSiegelSeries.Local.SiegelModule.Datum
