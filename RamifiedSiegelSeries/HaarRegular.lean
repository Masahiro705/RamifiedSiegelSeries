module

public import RamifiedSiegelSeries.HaarShell
public import RamifiedSiegelSeries.StandardOperator
public import Mathlib.Analysis.Normed.Ring.Finite

/-! # Measurability by periodicity and the absolute value of the conductor character -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {ψ : AddChar F ℂ} [∀ r, Fintype (Level π r)]

theorem ConductorZero.norm (hψ : ConductorZero π ψ)
    (hden : ∀ z : F, ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z)
    (z : F) : ‖ψ z‖ = 1 := by
  obtain ⟨r, a, ha⟩ := hden z
  have h := AddChar.norm_apply (hψ.level r) (residue π r a)
  rwa [hψ.level_apply, ha, inv_mul_cancel_left₀ (pow_ne_zero r hψ.map_ne)] at h

variable [MeasurableSpace F] [MeasurableAdd F] [MeasurableMul F]

/-- A function constant on translates of a scaled lattice is measurable.
Use the countable exhaustion by fractional lattices after rescaling.
The scaling does not have to preserve the measure. -/
theorem measurable_of_scaled_period (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (hl : MeasurableSet (haarLattice O F n))
    (hden : ∀ z : F, ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z)
    {b : F} (hb : b ≠ 0) {f : Sym n F → ℂ}
    (hf : ∀ X Y : Sym n F, ∀ D : Sym n O, X.val = Y.val + b • (integralSym F D).val →
      f X = f Y) :
    Measurable (fun x => f ((symEntryEquiv n F).symm x)) := by
  classical
  let T := fun (x : Sym2 (Fin n) → F) i => b⁻¹ * x i
  have ht : Measurable T := Measurable.of_eval fun i => (measurable_pi_apply i).const_mul _
  let S := fun (r : ℕ) (s : Sym2 (Fin n) → Level π r) => T ⁻¹' residueCell F π r s
  have hs (r : ℕ) (s : Sym2 (Fin n) → Level π r) : MeasurableSet (S r s) :=
    (residueCell_measurable hι hπ hl s).preimage ht
  have hcon (r : ℕ) (s : Sym2 (Fin n) → Level π r) (x y) (hx : x ∈ S r s) (hy : y ∈ S r s) :
      f ((symEntryEquiv n F).symm x) = f ((symEntryEquiv n F).symm y) := by
    obtain ⟨z, hz⟩ := residueCell_translate hι hπ s
    have hxy (i) : ∃ a : O, x i = y i + b * algebraMap O F a := by
      change T x ∈ residueCell F π r s at hx
      change T y ∈ residueCell F π r s at hy
      rw [hz] at hx hy
      obtain ⟨u, hu⟩ := hx i
      obtain ⟨v, hv⟩ := hy i
      refine ⟨u-v, ?_⟩
      change algebraMap O F u = z i + b⁻¹ * x i at hu
      change algebraMap O F v = z i + b⁻¹ * y i at hv
      rw [map_sub, hu, hv, add_sub_add_left_eq_sub, mul_sub, mul_inv_cancel_left₀ hb,
        mul_inv_cancel_left₀ hb, add_sub_cancel]
    choose d hd using hxy
    exact hf _ _ ((symEntryEquiv n O).symm d) (Matrix.ext fun i j => hd s(i,j))
  intro U _
  let V := (fun x => f ((symEntryEquiv n F).symm x)) ⁻¹' U
  have hu : V = ⋃ r, ⋃ s, ⋃ (_ : S r s ⊆ V), S r s := by
    ext x
    constructor
    · intro hx
      have hmem : T x ∈ ⋃ r, fractionalVectors F π r (Sym2 (Fin n)) := by
        rw [iUnion_fractionalVectors hden]
        exact Set.mem_univ _
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hmem
      rw [fractionalVectors_eq_iUnion] at hr
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hr
      have hsub : S r s ⊆ V := by
        intro y hy
        change f ((symEntryEquiv n F).symm y) ∈ U
        rw [hcon r s y x hy hs]
        exact hx
      exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion₂.mpr ⟨s, hsub, hs⟩⟩
    · intro hx
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
      obtain ⟨s, hsub, hxs⟩ := Set.mem_iUnion₂.mp hr
      exact hsub hxs
  change MeasurableSet V
  rw [hu]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun s =>
    MeasurableSet.iUnion fun _ => hs r s

end RamifiedSiegelSeries.Local
