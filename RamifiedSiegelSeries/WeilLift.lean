module

public import RamifiedSiegelSeries.ParityDet
public import RamifiedSiegelSeries.SchrodingerSchur

/-!
# A multiplicative lift of symplectic automorphisms

The determinant quotient detects scalars, even in the small odd fields.
No presentation or perfectness of the group is needed. The lift is
functorial under any action fixing the centre and commuting with reflection.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module
open scoped Classical

variable {X : Type*} [AddCommGroup X] [Fintype X]

theorem parityDet_scale (hX : ∀ x : X, -x = x → x = 0)
    {T : (X → ℂ) ≃ₗ[ℂ] (X → ℂ)} (ht : ParityStable T) (c : ℂˣ) :
    parityDet (c • T) = (c : ℂ) * parityDet T := by
  let A := LinearEquiv.smulOfUnit (M := X → ℂ) c
  have h : ParityStable A := fun _ _ => rfl
  rw [show c • T = A * T by apply LinearEquiv.ext; intro; rfl,
    parityDet_mul h ht, parityDet_diag hX h (fun _ => (c : ℂ)) (by intros; rfl)]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n : ℕ}
    {g : MulAut (Heis B n)}
    {S T : ((Fin n → V) → ℂ) ≃ₗ[ℂ] ((Fin n → V) → ℂ)}

local notation "L" => ((Fin n → V) → ℂ)
local notation "G" => (L ≃ₗ[ℂ] L)

/-- The three conditions used to characterize the lift pointwise. -/
structure WeilNormalized (ψ : AddChar K ℂ) (g : MulAut (Heis B n)) (T : G) : Prop where
  covariance : Implements ψ g T
  parity : ParityStable T
  det : parityDet T = 1

theorem WeilNormalized.unique (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0)
    (hu : WeilNormalized ψ g S) (hv : WeilNormalized ψ g T) : S = T := by
  obtain ⟨c, hc⟩ := Implements.scalar hp hψ hu.covariance hv.covariance
  have hne : c ≠ 0 := by
    intro h
    have he : (1 : L) = 0 := S.injective (by rw [hc,h,zero_smul,map_zero])
    exact one_ne_zero he
  have he : S = (Units.mk0 c hne) • T := LinearEquiv.ext hc
  have h := hu.det
  rw [he, parityDet_scale (tuple_neg_fixed h2) hv.parity, hv.det,mul_one] at h
  exact LinearEquiv.ext fun f => (hc f).trans (by change c = 1 at h; rw [h, one_smul])

omit [Fintype V] in
theorem WeilNormalized.mul {g' : MulAut (Heis B n)}
    (hu : WeilNormalized ψ g S) (hv : WeilNormalized ψ g' T) :
    WeilNormalized ψ (g * g') (S * T) :=
  ⟨hu.covariance.mul hv.covariance, hu.parity.mul hv.parity, by
    rw [parityDet_mul hu.parity hv.parity, hu.det, hv.det, one_mul]⟩

theorem weil_normalized_exists (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) (hc : ∀ z : K, g ⟨0,0,z⟩ = ⟨0,0,z⟩)
    (hg : ∀ a, g ⟨-a.r,-a.s,a.z⟩ = ⟨-(g a).r,-(g a).s,(g a).z⟩) :
    ∃ T, WeilNormalized ψ g T := by
  obtain ⟨T,hT⟩ := implements_exists hs hp h2 hψ hc
  have ht : ParityStable T := Implements.reflection_commutes hp h2 hψ hT hg
  let c := (Units.mk0 (parityDet T) (parityDet_ne_zero ht))⁻¹
  refine ⟨c • T, ?_, ?_, ?_⟩
  · intro a f
    rw [LinearEquiv.smul_apply, hT, LinearEquiv.smul_apply, map_smul]
  · intro f x
    simp only [LinearEquiv.smul_apply, Pi.smul_apply, ht f x]
  · rw [parityDet_scale (tuple_neg_fixed h2) ht]
    exact inv_mul_cancel₀ (parityDet_ne_zero ht)

variable {H : Type*} [Group H] (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) (A : H →* MulAut (Heis B n))
    (hc : ∀ s (z : K), A s ⟨0,0,z⟩ = ⟨0,0,z⟩)
    (hg : ∀ s a, A s ⟨-a.r,-a.s,a.z⟩ = ⟨-(A s a).r,-(A s a).s,(A s a).z⟩)

/-- A genuine representation of any such acting group. -/
def weilLift : H →* G where
  toFun s := (weil_normalized_exists hs hp h2 hψ (hc s) (hg s)).choose
  map_one' := by
    have h := (weil_normalized_exists hs hp h2 hψ (hc 1) (hg 1)).choose_spec
    refine WeilNormalized.unique hp h2 hψ h ?_
    rw [map_one]
    exact ⟨fun _ _ => rfl,fun _ _ => rfl, by simp [parityDet]⟩
  map_mul' s t := by
    have h := (weil_normalized_exists hs hp h2 hψ (hc (s*t)) (hg (s*t))).choose_spec
    refine WeilNormalized.unique hp h2 hψ h ?_
    rw [map_mul]
    exact (weil_normalized_exists hs hp h2 hψ (hc s) (hg s)).choose_spec.mul
      (weil_normalized_exists hs hp h2 hψ (hc t) (hg t)).choose_spec

theorem weilLift_spec (s : H) :
    WeilNormalized ψ (A s) (weilLift hs hp h2 hψ A hc hg s) :=
  (weil_normalized_exists hs hp h2 hψ (hc s) (hg s)).choose_spec

theorem weilLift_unique (R : H →* G) (hR : ∀ s, WeilNormalized ψ (A s) (R s)) :
    R = weilLift hs hp h2 hψ A hc hg :=
  MonoidHom.ext fun s => (hR s).unique hp h2 hψ (weilLift_spec hs hp h2 hψ A hc hg s)

end RamifiedSiegelSeries.FiniteFourier
