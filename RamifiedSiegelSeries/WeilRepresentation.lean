module

public import RamifiedSiegelSeries.WeilLift
public import RamifiedSiegelSeries.SymplecticAction

/-!
# The finite Weil representation in the Schrödinger model

The group in the domain is Mathlib's full symplectic matrix group.
The right action by the inverse on row coordinates accounts for the
sign of the phase and the direction of the change of variables.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Matrix Local Module
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n : ℕ}
    (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0)

local notation "L" => ((Fin n → V) → ℂ)
local notation "G" => (L ≃ₗ[ℂ] L)

/-- The determinant-normalized Weil representation for the pairing B. -/
def weilRepresentation (n : ℕ) :
    symplecticGroup (Fin n) K →* (((Fin n → V) → ℂ) ≃ₗ[ℂ] ((Fin n → V) → ℂ)) :=
  weilLift hs hp h2 hψ (symplecticAction hs n) (symplecticAction_center hs)
    (symplecticAction_neg hs)

theorem weilRepresentation_spec (g : symplecticGroup (Fin n) K) :
    WeilNormalized ψ (symplecticAction hs n g) (weilRepresentation hs hp h2 hψ n g) :=
  weilLift_spec hs hp h2 hψ _ _ _ g

theorem weil_covariance (g : symplecticGroup (Fin n) K) (a : Heis B n) (f : L) :
    weilRepresentation hs hp h2 hψ n g (schrodinger ψ a f) =
      schrodinger ψ (symplecticAction hs n g a) (weilRepresentation hs hp h2 hψ n g f) :=
  (weilRepresentation_spec hs hp h2 hψ g).covariance a f

theorem weil_unique (R : symplecticGroup (Fin n) K →* G)
    (hR : ∀ g, Implements ψ (symplecticAction hs n g) (R g))
    (hd : ∀ g, parityDet (R g) = 1) : R = weilRepresentation hs hp h2 hψ n := by
  apply weilLift_unique
  exact fun g => ⟨hR g, (hR g).reflection_commutes hp h2 hψ (symplecticAction_neg hs g), hd g⟩

/-- The unipotent acts diagonally with value one at the origin. -/
def upperEquiv (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ) (S : Sym n K) : G where
  toFun := unipotent B ψ S
  invFun f x := ψ (-pair (halfGram B x) S.val) * f x
  map_add' _ _ := by funext x; simp [unipotent, mul_add]
  map_smul' _ _ := by funext x; simp [unipotent, mul_left_comm]
  left_inv _ := by
    funext x
    simp [unipotent, ← mul_assoc, ← AddChar.map_add_eq_mul, AddChar.map_zero_eq_one]
  right_inv _ := by
    funext x
    simp [unipotent, ← mul_assoc, ← AddChar.map_add_eq_mul, AddChar.map_zero_eq_one]

/-- First formula of (13.1), with no character ambiguity, including over F₃. -/
theorem weil_upper (S : Sym n K) (f : L) :
    weilRepresentation hs hp h2 hψ n (spUpper S) f = unipotent B ψ S f := by
  have hu : Implements ψ (symplecticAction hs n (spUpper S)) (upperEquiv B ψ S) := by
    intro a u
    rw [symplecticAction_upper]
    exact unipotent_covariance hs h2 ψ S a u
  have he : ParityStable (upperEquiv B ψ S) :=
    hu.reflection_commutes hp h2 hψ (symplecticAction_neg hs _)
  have hd : parityDet (upperEquiv B ψ S) = 1 := by
    rw [parityDet_diag (tuple_neg_fixed h2) he
      (fun x => ψ (pair (halfGram B x) S.val)) (by intros; rfl)]
    simp [pair,halfGram,AddChar.map_zero_eq_one]
  rw [(weilRepresentation_spec hs hp h2 hψ (spUpper S)).unique hp h2 hψ
    (show WeilNormalized ψ _ (upperEquiv B ψ S) from ⟨hu,he,hd⟩)]
  rfl

/-- The projector used for the Fourier compression is literally the
average of the Weil representation over the Siegel unipotent. -/
theorem weil_projector [Fintype K] (f : L) (x : Fin n → V) :
    projector B ψ f x = ((Fintype.card K : ℂ) ^ (n*(n+1)/2))⁻¹ *
      ∑ S : Sym n K, weilRepresentation hs hp h2 hψ n (spUpper S) f x := by
  simp only [projector, weil_upper]

end RamifiedSiegelSeries.FiniteFourier
