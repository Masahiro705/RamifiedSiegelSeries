module

public import RamifiedSiegelSeries.WeilLevi
public import RamifiedSiegelSeries.WeilUnitary
public import RamifiedSiegelSeries.FullSymplectic

/-!
# Characterization and compression of the finite Weil representation

The prescribed Heisenberg covariance and the upper quadratic phases
determine one and only one genuine representation. We also prove the
generator formulas independently characterize it, without assuming
covariance, and compare the Weyl compression with the rank matrix C.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Matrix Module Local
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n m : ℕ}
    (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0)

local notation "L" => ((Fin n → V) → ℂ)
local notation "G" => (L ≃ₗ[ℂ] L)
local notation "Sp" => symplecticGroup (Fin n) K

/-- The entire phase-space group preserves the Hermitian form. -/
theorem fullWeil_unitary (g : fullSp B n) (f u : L) :
    countingForm (fullWeil hs hp h2 hψ n g f) (fullWeil hs hp h2 hψ n g u) =
      countingForm f u := by
  apply Implements.unitary hp h2 hψ (fullWeil_spec hs hp h2 hψ g).covariance
  let _ : Finite (fullSp B n) := Finite.of_injective
    (fun a : fullSp B n => (a.val : PhaseSpace V n → PhaseSpace V n))
    (fun a b h => Subtype.ext (LinearEquiv.ext (congrFun h)))
  obtain ⟨r,hr,he⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,by rw [← map_pow,he,map_one]⟩

/-- The negative transform, with the exact phase for w = (0,−I; I,0). -/
theorem weil_weyl (f : L) :
    weilRepresentation hs hp h2 hψ n (spWeyl n K) f =
      (weilGamma B ψ ^ n)⁻¹ • fourier B ψ f :=
  weil_weyl_of_upper hs hp h2 hψ _ (fun g => (weilRepresentation_spec hs hp h2 hψ g).covariance)
    (weil_upper hs hp h2 hψ) f

/-- The unipotent average and Weyl action realize the compressed transform
on every function, with the normalizing phase kept explicit. -/
theorem weil_compression (f : L) :
    projector B ψ (weilRepresentation hs hp h2 hψ n (spWeyl n K) (projector B ψ f)) =
      (weilGamma B ψ ^ n)⁻¹ • compressed B ψ f := by
  rw [weil_weyl,compressed]
  funext u
  simp only [Pi.smul_apply,projector_apply hs h2 hψ]
  split_ifs <;> simp

/-- On rank functions for a split odd space this is the previous rank
matrix C multiplied by the inverse Weil phase. -/
theorem weil_rank_compression (h : SplitOdd B m) (n : ℕ) (f : CVec (min m n)) :
    projector B ψ (weilRepresentation h.symm h.perfect h.odd hψ n (spWeyl n K)
        (projector B ψ (rankLift B m n f))) =
      (weilGamma B ψ ^ n)⁻¹ • rankLift B m n (C (Fintype.card K) m n *ᵥ f) := by
  rw [weil_compression, compression_intertwines h hψ]

variable [DecidableEq K]

/-- The determinant character in the Levi operator is forced. -/
theorem weil_levi (a : GeneralLinearGroup (Fin n) K) (f : L) :
    weilRepresentation hs hp h2 hψ n (spLevi a) f =
      leviAction (fun x => (quadraticChar K x : ℂ)) a f :=
  weil_levi_of_upper hs hp h2 hψ _ (fun g => (weilRepresentation_spec hs hp h2 hψ g).covariance)
    (weil_upper hs hp h2 hψ) a f

/-- The three explicit formulas in (13.1), with no relations postulated. -/
def GeneratorFormulas (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ)
    (R : Sp →* G) : Prop :=
  (∀ (S : Sym n K) f, R (spUpper S) f = unipotent B ψ S f) ∧
  (∀ a f, R (spLevi a) f = leviAction (fun x => (quadraticChar K x : ℂ)) a f) ∧
  ∀ f, R (spWeyl n K) f = (weilGamma B ψ ^ n)⁻¹ • fourier B ψ f

theorem weil_generators (n : ℕ) :
    GeneratorFormulas B ψ (weilRepresentation hs hp h2 hψ n) :=
  ⟨weil_upper hs hp h2 hψ, weil_levi hs hp h2 hψ, weil_weyl hs hp h2 hψ⟩

theorem GeneratorFormulas.unique {R S : Sp →* G}
    (hR : GeneratorFormulas B ψ R) (hS : GeneratorFormulas B ψ S) : R = S :=
  symplectic_hom_ext
    (fun U => LinearEquiv.ext fun f => (hR.1 U f).trans (hS.1 U f).symm)
    (fun a => LinearEquiv.ext fun f => (hR.2.1 a f).trans (hS.2.1 a f).symm)
    (LinearEquiv.ext fun f => (hR.2.2 f).trans (hS.2.2 f).symm)

include hs hp h2 hψ in
/-- The three formulas extend to a unique homomorphism on the matrix group. -/
theorem weil_existsUnique (n : ℕ) :
    ∃! R : symplecticGroup (Fin n) K →* (((Fin n → V) → ℂ) ≃ₗ[ℂ] ((Fin n → V) → ℂ)),
      GeneratorFormulas B ψ R :=
  ⟨_, weil_generators hs hp h2 hψ n, fun _ h => h.unique (weil_generators hs hp h2 hψ n)⟩

omit [DecidableEq K] in
include hp h2 hψ in
/-- Even in the exceptional small rank, covariance and just the upper
formula suffice to fix the choice of linearization. -/
theorem weil_existsUnique_of_upper (n : ℕ) :
    ∃! R : symplecticGroup (Fin n) K →* (((Fin n → V) → ℂ) ≃ₗ[ℂ] ((Fin n → V) → ℂ)),
      (∀ g, Implements ψ (symplecticAction hs n g) (R g)) ∧
      ∀ (S : Sym n K) f, R (spUpper S) f = unipotent B ψ S f := by
  refine ⟨weilRepresentation hs hp h2 hψ n,
    ⟨fun g => (weilRepresentation_spec hs hp h2 hψ g).covariance,
     weil_upper hs hp h2 hψ⟩, ?_⟩
  rintro R ⟨hR,hu⟩
  exact GeneratorFormulas.unique
    ⟨hu, weil_levi_of_upper hs hp h2 hψ R hR hu, weil_weyl_of_upper hs hp h2 hψ R hR hu⟩
    (weil_generators hs hp h2 hψ n)

end RamifiedSiegelSeries.FiniteFourier
