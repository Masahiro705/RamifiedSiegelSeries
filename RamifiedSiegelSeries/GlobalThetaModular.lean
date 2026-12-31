module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Theta series of small weight

The transformation laws for S and T, holomorphy, and constant term 1
identify the series with the normalized Eisenstein series for every even
weight from 4 to 10. The difference defines a cusp form and the entire
cusp space vanishes in these weights.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open UpperHalfPlane ModularForm SlashInvariantForm SlashInvariantFormClass
  OnePoint Filter
open scoped MatrixGroups Topology Manifold

theorem theta_slash {k : ℕ} (f : ℍ → ℂ)
    (hT : ∀ z : ℍ, f (ModularGroup.T • z) = f z)
    (hS : ∀ z : ℍ, f (ModularGroup.S • z) = (z:ℂ)^k * f z)
    (γ : SL(2, ℤ)) : f ∣[(k:ℤ)] γ = f := by
  apply slash_action_generators_SL2Z
  · funext z
    rw [SL_slash_apply,hS,ModularGroup.denom_S,zpow_neg,zpow_natCast]
    field_simp [z.ne_zero]
  · funext z
    rw [SL_slash_apply,hT]
    simp [denom]

theorem theta_eq_E_of_weight_lt_twelve {k : ℕ}
    (hk : 3 ≤ k) (he : Even k) (ht : k < 12)
    (f : ℍ → ℂ)
    (hT : ∀ z : ℍ, f (ModularGroup.T • z) = f z)
    (hS : ∀ z : ℍ, f (ModularGroup.S • z) = (z:ℂ)^k * f z)
    (hd : MDiff f) (hi : Tendsto f atImInfty (𝓝 1)) :
    ∀ z, f z = E hk z := by
  let g := f - ⇑(E hk)
  have hg (γ : SL(2, ℤ)) : g ∣[(k:ℤ)] γ = g := by
    have hE : ⇑(E hk) ∣[(k:ℤ)] γ = ⇑(E hk) :=
      slash_action_eq (E hk) _ ⟨γ,rfl⟩
    calc
      _ = f ∣[(k:ℤ)] γ - (⇑(E hk) ∣[(k:ℤ)] γ) := by
        funext z
        simp only [g,Pi.sub_apply,SL_slash_apply,sub_mul]
      _ = _ := by rw [theta_slash f hT hS,hE]
  let F : CuspForm 𝒮ℒ k :=
    { toFun := g
      slash_action_eq' := fun _ ⟨γ,hγ⟩ ↦ hγ ▸ hg γ
      holo' := hd.sub (E hk).holo'
      zero_at_cusps' {c} hc := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hg γ]
        have hl := hi.sub (EisensteinSeries.tendsto_E_atImInfty hk he)
        rw [sub_self] at hl
        exact hl }
  have hF : F = 0 := rank_zero_iff_forall_zero.mp
    (CuspForm.rank_eq_zero_of_weight_lt_twelve (by omega : (k:ℤ) < 12)) F
  intro z
  exact sub_eq_zero.mp (show F z = 0 by rw [hF]; rfl)

theorem theta_eq_E {k : ℕ} (hk : k = 4 ∨ k = 8) (f : ℍ → ℂ)
    (hT : ∀ z : ℍ, f (ModularGroup.T • z) = f z)
    (hS : ∀ z : ℍ, f (ModularGroup.S • z) = (z:ℂ)^k * f z)
    (hd : MDiff f) (hi : Tendsto f atImInfty (𝓝 1)) :
    ∀ z, f z = E (by omega : 3 ≤ k) z :=
  theta_eq_E_of_weight_lt_twelve (by omega) (by rcases hk with rfl|rfl <;> norm_num)
    (by omega) f hT hS hd hi


section Average
variable {ι : Type*} [Fintype ι]

/-- Normalized weighted average over a finite family of theta series. -/
def genusTheta (w : ι → ℂ) (f : ι → ℍ → ℂ) (z : ℍ) : ℂ :=
  (∑ i, w i * f i z) / (∑ i, w i)

theorem genusTheta_eq_of_eq (w : ι → ℂ) (hw : ∑ i, w i ≠ 0)
    (f : ι → ℍ → ℂ) (g : ℍ → ℂ) (h : ∀ i z, f i z = g z) (z : ℍ) :
    genusTheta w f z = g z := by
  simp only [genusTheta,h,← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ hw

theorem genusTheta_eq_E {k : ℕ} (hk : k = 4 ∨ k = 8)
    (w : ι → ℂ) (hw : ∑ i, w i ≠ 0) (f : ι → ℍ → ℂ)
    (hT : ∀ i (z : ℍ), f i (ModularGroup.T • z) = f i z)
    (hS : ∀ i (z : ℍ), f i (ModularGroup.S • z) = (z:ℂ)^k * f i z)
    (hd : ∀ i, MDiff (f i)) (hi : ∀ i, Tendsto (f i) atImInfty (𝓝 1)) :
    ∀ z, genusTheta w f z = E (by omega : 3 ≤ k) z :=
  genusTheta_eq_of_eq w hw f _
    (fun i => theta_eq_E hk (f i) (hT i) (hS i) (hd i) (hi i))

/-- The usual genus weights when the automorphism groups are finite. -/
def autWeight (Aut : ι → Type*) [∀ i, Fintype (Aut i)] (i : ι) : ℂ :=
  (Fintype.card (Aut i) : ℂ)⁻¹

theorem mass_ne_zero [Nonempty ι] (Aut : ι → Type*) [∀ i, Fintype (Aut i)]
    [∀ i, Nonempty (Aut i)] : ∑ i, autWeight Aut i ≠ 0 := by
  have hp : 0 < ∑ i, (Fintype.card (Aut i) : ℝ)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (by exact_mod_cast Fintype.card_pos))
      Finset.univ_nonempty
  simpa [autWeight] using Complex.ofReal_ne_zero.mpr hp.ne'

theorem genusTheta_autWeight_eq_E [Nonempty ι] (Aut : ι → Type*) [∀ i, Fintype (Aut i)]
    [∀ i, Group (Aut i)] {k : ℕ} (hk : k = 4 ∨ k = 8) (f : ι → ℍ → ℂ)
    (hT : ∀ i (z : ℍ), f i (ModularGroup.T • z) = f i z)
    (hS : ∀ i (z : ℍ), f i (ModularGroup.S • z) = (z:ℂ)^k * f i z)
    (hd : ∀ i, MDiff (f i)) (hi : ∀ i, Tendsto (f i) atImInfty (𝓝 1)) :
    ∀ z, genusTheta (autWeight Aut) f z = E (by omega : 3 ≤ k) z :=
  genusTheta_eq_E hk _ (mass_ne_zero Aut) f hT hS hd hi

end Average
end RamifiedSiegelSeries.Elliptic
