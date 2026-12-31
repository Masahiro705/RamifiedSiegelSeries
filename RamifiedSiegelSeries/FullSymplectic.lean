module

public import RamifiedSiegelSeries.WeilRepresentation
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The full symplectic group of the phase space

The alternating form on Vⁿ × Vⁿ is the commutator pairing of the
Heisenberg group. All its linear isometries act on the Schrödinger model.
Right multiplication of the rows by inverse scalar matrices pulls this
representation back to the symplectic group of degree n.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Matrix Module Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {n : ℕ}

abbrev PhaseSpace (V : Type*) (n : ℕ) := (Fin n → V) × (Fin n → V)

theorem tuplePair_smul_left (c : K) (x y : Fin n → V) :
    tuplePair B (c • x) y = c * tuplePair B x y := by
  simp [tuplePair, mul_sum]

theorem tuplePair_smul_right (c : K) (x y : Fin n → V) :
    tuplePair B x (c • y) = c * tuplePair B x y := by
  simp [tuplePair, mul_sum]

def phaseForm (B : V →ₗ[K] V →ₗ[K] K) (n : ℕ) :
    PhaseSpace V n →ₗ[K] PhaseSpace V n →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => tuplePair B x.1 y.2 - tuplePair B y.1 x.2)
    (by intros; simp; ring)
    (by intros; simp [tuplePair_smul_left, tuplePair_smul_right, mul_sub])
    (by intros; simp; ring)
    (by intros; simp [tuplePair_smul_left, tuplePair_smul_right, mul_sub])

theorem phaseForm_apply (x y : PhaseSpace V n) :
    phaseForm B n x y = tuplePair B x.1 y.2 - tuplePair B y.1 x.2 := rfl

theorem phaseForm_alt (B : V →ₗ[K] V →ₗ[K] K) (n : ℕ) : (phaseForm B n).IsAlt :=
  fun _ => sub_self _

theorem phaseForm_nondegenerate (hs : ∀ x y, B x y = B y x)
    (hp : Function.Surjective B.flip) (n : ℕ) : (phaseForm B n).Nondegenerate := by
  have sep (x : Fin n → V) (hx : ∀ y, tuplePair B x y = 0) : x = 0 := by
    funext i
    by_contra hi
    obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one K (show x i ≠ 0 from hi)
    obtain ⟨y,rfl⟩ := hp f
    change B (x i) y = 1 at hf
    have h := hx (Pi.single i y)
    rw [tuplePair, sum_eq_single i] at h
    · simp [hf] at h
    · intro j _ hj
      simp [hj]
    simp
  have left : (phaseForm B n).SeparatingLeft := by
    intro x hx
    apply Prod.ext
    · exact sep x.1 fun y => by simpa [phaseForm_apply] using hx (0,y)
    · exact sep x.2 fun y => by
        rw [tuplePair_symm hs]
        simpa [phaseForm_apply] using hx (y,0)
  refine ⟨left, fun y hy => left y (fun x => ?_)⟩
  rw [phaseForm_apply, sub_eq_zero]
  exact (sub_eq_zero.mp (show tuplePair B x.1 y.2 - tuplePair B y.1 x.2 = 0 from hy x)).symm

/-- All linear automorphisms of the phase space preserving the alternating form. -/
def fullSp (B : V →ₗ[K] V →ₗ[K] K) (n : ℕ) :
    Subgroup (PhaseSpace V n ≃ₗ[K] PhaseSpace V n) where
  carrier := {g | ∀ x y, phaseForm B n (g x) (g y) = phaseForm B n x y}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh x y := (hg (h x) (h y)).trans (hh x y)
  inv_mem' {g} hg x y := by
    have h := hg (g.symm x) (g.symm y)
    rw [g.apply_symm_apply, g.apply_symm_apply] at h
    exact h.symm

def phaseAction (g : PhaseSpace V n ≃ₗ[K] PhaseSpace V n) (x : Heis B n) : Heis B n :=
  ⟨(g (x.r,x.s)).1, (g (x.r,x.s)).2, x.z⟩

theorem phaseAction_product (g : fullSp B n) (x y : Heis B n) :
    phaseAction g.val (x*y) = phaseAction g.val x * phaseAction g.val y := by
  have h := g.property (x.r,x.s) (y.r,y.s)
  simp only [phaseForm_apply] at h
  have he : g.val (x.r+y.r,x.s+y.s) = g.val (x.r,x.s) + g.val (y.r,y.s) :=
    map_add g.val (x.r,x.s) (y.r,y.s)
  simp [phaseAction, Heis.mul_def, h, he]

def fullSpAction (B : V →ₗ[K] V →ₗ[K] K) (n : ℕ) : fullSp B n →* MulAut (Heis B n) where
  toFun g :=
    { toFun := phaseAction g.val
      invFun := phaseAction g.val.symm
      left_inv := fun x => by simp [phaseAction]
      right_inv := fun x => by simp [phaseAction]
      map_mul' := phaseAction_product g }
  map_one' := by apply MulEquiv.ext; intro; rfl
  map_mul' := by intros; apply MulEquiv.ext; intro; rfl

theorem fullSpAction_center (g : fullSp B n) (z : K) :
    fullSpAction B n g ⟨0,0,z⟩ = ⟨0,0,z⟩ := by
  change phaseAction g.val (⟨0,0,z⟩ : Heis B n) = _
  simp [phaseAction, show g.val (0,0) = 0 from map_zero g.val]

theorem fullSpAction_neg (g : fullSp B n) (x : Heis B n) :
    fullSpAction B n g ⟨-x.r,-x.s,x.z⟩ =
      ⟨-(fullSpAction B n g x).r, -(fullSpAction B n g x).s, (fullSpAction B n g x).z⟩ := by
  change phaseAction g.val (⟨-x.r,-x.s,x.z⟩ : Heis B n) =
    ⟨-(g.val (x.r,x.s)).1, -(g.val (x.r,x.s)).2, x.z⟩
  simp [phaseAction, show g.val (-x.r,-x.s) = -g.val (x.r,x.s) from map_neg g.val (x.r,x.s)]

/-- The action on the phase coordinates of a row. -/
def matrixPhase (hs : ∀ x y, B x y = B y x) (g : symplecticGroup (Fin n) K)
    (p : PhaseSpace V n) : PhaseSpace V n :=
  let a := symplecticAction hs n g ⟨p.1,p.2,0⟩
  (a.r,a.s)

theorem matrixPhase_mul (hs : ∀ x y, B x y = B y x)
    (g h : symplecticGroup (Fin n) K) (p : PhaseSpace V n) :
    matrixPhase hs (g*h) p = matrixPhase hs g (matrixPhase hs h p) := by
  unfold matrixPhase
  rw [map_mul]
  rfl

theorem matrixPhase_one (hs : ∀ x y, B x y = B y x) (p : PhaseSpace V n) :
    matrixPhase hs (1 : symplecticGroup (Fin n) K) p = p := by
  unfold matrixPhase
  rw [map_one]
  rfl

theorem matrixPhase_add (hs : ∀ x y, B x y = B y x)
    (g : symplecticGroup (Fin n) K) (p q : PhaseSpace V n) :
    matrixPhase hs g (p+q) = matrixPhase hs g p + matrixPhase hs g q := by
  simp [matrixPhase, symplecticAction, rowAction, rightMul_add, add_left_comm, add_comm]

theorem matrixPhase_smul (hs : ∀ x y, B x y = B y x)
    (g : symplecticGroup (Fin n) K) (c : K) (p : PhaseSpace V n) :
    matrixPhase hs g (c • p) = c • matrixPhase hs g p := by
  have he (x : Fin n → V) (A : Matrix (Fin n) (Fin n) K) :
      rightMul (c • x) A = c • rightMul x A := by
    funext i
    simp only [rightMul, Pi.smul_apply, Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  simp [matrixPhase, symplecticAction, rowAction, he, smul_add]

/-- The natural homomorphism Sp(2n,K) → Sp(Vⁿ ⊕ Vⁿ). -/
def matrixToFullSp (hs : ∀ x y, B x y = B y x) (n : ℕ) :
    symplecticGroup (Fin n) K →* fullSp B n where
  toFun g := ⟨{
    toFun := matrixPhase hs g
    invFun := matrixPhase hs g⁻¹
    left_inv := fun x => by rw [← matrixPhase_mul, inv_mul_cancel, matrixPhase_one]
    right_inv := fun x => by rw [← matrixPhase_mul, mul_inv_cancel, matrixPhase_one]
    map_add' := matrixPhase_add hs g
    map_smul' := matrixPhase_smul hs g },
    fun x y => rowAction_form hs ⟨x.1,x.2,0⟩ ⟨y.1,y.2,0⟩ g⁻¹⟩
  map_one' := Subtype.ext (LinearEquiv.ext (matrixPhase_one hs))
  map_mul' g h := Subtype.ext (LinearEquiv.ext (matrixPhase_mul hs g h))

theorem fullSpAction_restrict (hs : ∀ x y, B x y = B y x)
    (g : symplecticGroup (Fin n) K) :
    fullSpAction B n (matrixToFullSp hs n g) = symplecticAction hs n g :=
  MulEquiv.ext fun _ => rfl

private theorem rightMul_separates [Nontrivial V] {A C : Matrix (Fin n) (Fin n) K}
    (h : ∀ x : Fin n → V, rightMul x A = rightMul x C) : A = C := by
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  apply Matrix.ext
  intro i j
  apply smul_left_injective K hv
  simpa [rightMul, Pi.single_apply, smul_ite] using congrFun (h (Pi.single i v)) j

theorem matrixToFullSp_injective [Nontrivial V] (hs : ∀ x y, B x y = B y x)
    (n : ℕ) : Function.Injective (matrixToFullSp hs n) := by
  intro g h he
  have hh (p : PhaseSpace V n) : matrixPhase hs g p = matrixPhase hs h p :=
    congrArg (fun a : fullSp B n => a.val p) he
  have hz (A : Matrix (Fin n) (Fin n) K) : rightMul (0 : Fin n → V) A = 0 := by
    funext i; simp [rightMul]
  have h₁ (x : Fin n → V) :
      rightMul x (g⁻¹).val.toBlocks₁₁ = rightMul x (h⁻¹).val.toBlocks₁₁ ∧
      rightMul x (g⁻¹).val.toBlocks₁₂ = rightMul x (h⁻¹).val.toBlocks₁₂ := by
    simpa [matrixPhase, symplecticAction, rowAction, hz] using hh (x,0)
  have h₂ (x : Fin n → V) :
      rightMul x (g⁻¹).val.toBlocks₂₁ = rightMul x (h⁻¹).val.toBlocks₂₁ ∧
      rightMul x (g⁻¹).val.toBlocks₂₂ = rightMul x (h⁻¹).val.toBlocks₂₂ := by
    simpa [matrixPhase, symplecticAction, rowAction, hz] using hh (0,x)
  apply inv_injective
  exact Subtype.ext (ext_iff_blocks.mpr
    ⟨rightMul_separates (fun x => (h₁ x).1), rightMul_separates (fun x => (h₁ x).2),
     rightMul_separates (fun x => (h₂ x).1), rightMul_separates (fun x => (h₂ x).2)⟩)

variable [Fintype V] {ψ : AddChar K ℂ} (hs : ∀ x y, B x y = B y x)
    (hp : Function.Surjective B.flip) (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0)

open scoped Classical

/-- Genuine Weil representation on the full phase-space isometry group. -/
def fullWeil (n : ℕ) :
    fullSp B n →* (((Fin n → V) → ℂ) ≃ₗ[ℂ] ((Fin n → V) → ℂ)) :=
  weilLift hs hp h2 hψ (fullSpAction B n) fullSpAction_center fullSpAction_neg

theorem fullWeil_spec (g : fullSp B n) :
    WeilNormalized ψ (fullSpAction B n g) (fullWeil hs hp h2 hψ n g) :=
  weilLift_spec hs hp h2 hψ _ _ _ g

/-- Restricting to the original matrix group preserves every normalized phase. -/
theorem fullWeil_restrict (n : ℕ) :
    (fullWeil hs hp h2 hψ n).comp (matrixToFullSp hs n) = weilRepresentation hs hp h2 hψ n := by
  apply MonoidHom.ext
  intro g
  have h := fullWeil_spec hs hp h2 hψ (matrixToFullSp hs n g)
  rw [fullSpAction_restrict] at h
  exact h.unique hp h2 hψ (weilRepresentation_spec hs hp h2 hψ g)

/-- The Schrödinger operator remembers both phase coordinates, even when
the character on the centre has nonzero kernel. -/
theorem schrodinger_coords (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (hψ : ψ ≠ 0) (a b : Heis B n) (h : ∀ f, schrodinger ψ a f = schrodinger ψ b f) :
    (a.r,a.s) = (b.r,b.s) := by
  have hne (z : K) : ψ z ≠ 0 := by
    have ht : ψ z * ψ (-z) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    exact left_ne_zero_of_mul_eq_one ht
  apply Prod.ext
  · change a.r = b.r
    by_contra he
    have hv := congrFun (h (point a.r)) 0
    simp [schrodinger_apply, point, Ne.symm he, hne] at hv
  · change a.s = b.s
    have he (x : Fin n → V) :
        ψ (a.z + tuplePair B a.r a.s / 2) * ψ (tuplePair B x a.s) =
        ψ (b.z + tuplePair B b.r b.s / 2) * ψ (tuplePair B x b.s) := by
      simpa only [schrodinger_apply, Pi.one_apply, mul_one, ← AddChar.map_add_eq_mul,
        add_right_comm _ (tuplePair B x _)] using congrFun (h 1) x
    have h0 := he 0
    simp only [tuplePair_zero_left, AddChar.map_zero_eq_one, mul_one] at h0
    have ht (x : Fin n → V) : ψ (tuplePair B (a.s-b.s) x) = 1 := by
      have hx := he x
      rw [h0] at hx
      replace hx := mul_left_cancel₀ (hne _) hx
      rw [tuplePair_symm hs, sub_eq_add_neg, tuplePair_add_right, tuplePair_neg_right,
        AddChar.map_add_eq_mul, hx, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    by_contra hn
    have hw := tuple_orthogonality hp hψ (a.s-b.s)
    simp [ht, sub_ne_zero.mpr hn] at hw

/-- Faithfulness follows from covariance and the separation of phase coordinates. -/
theorem fullWeil_injective (n : ℕ) : Function.Injective (fullWeil hs hp h2 hψ n) := by
  intro g h he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro p
  let a : Heis B n := ⟨p.1,p.2,0⟩
  apply schrodinger_coords hs hp hψ (fullSpAction B n g a) (fullSpAction B n h a)
  intro f
  obtain ⟨u,rfl⟩ := (fullWeil hs hp h2 hψ n g).surjective f
  rw [← (fullWeil_spec hs hp h2 hψ g).covariance, he, (fullWeil_spec hs hp h2 hψ h).covariance]

theorem weilRepresentation_injective [Nontrivial V] (n : ℕ) :
    Function.Injective (weilRepresentation hs hp h2 hψ n) := by
  rw [← fullWeil_restrict hs hp h2 hψ]
  exact (fullWeil_injective hs hp h2 hψ n).comp (matrixToFullSp_injective hs n)

end RamifiedSiegelSeries.FiniteFourier
