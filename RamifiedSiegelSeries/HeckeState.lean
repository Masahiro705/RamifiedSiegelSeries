module

public import RamifiedSiegelSeries.Hecke
public import RamifiedSiegelSeries.WeylIwasawa
public import RamifiedSiegelSeries.CenteredEquation

/-!
# A finite set of states for dilations of ramified sections

We use the actual image of integral symplectic matrices modulo the
uniformizer. Surjectivity onto the full residue group is unnecessary.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n : ℕ}
    {χ : F → ℂ} {f : Block n F → ℂ}

def PrincipalSection (π : O) (χ : F → ℂ) (f : Block n F → ℂ) : Prop :=
  K1Invariant π f ∧ ∀ A B D : Matrix (Fin n) (Fin n) F,
    fromBlocks A B 0 D ∈ symplecticGroup (Fin n) F → ∀ x,
    f (fromBlocks A B 0 D * x) = χ D.det * f x

theorem PrincipalSection.congr (hf : PrincipalSection π χ f) {G H : Block n O}
    (hg : G ∈ symplecticGroup (Fin n) O) (hh : H ∈ symplecticGroup (Fin n) O)
    (he : (residue π 1).mapMatrix G = (residue π 1).mapMatrix H) :
    f (G.map (algebraMap O F)) = f (H.map (algebraMap O F)) := by
  have h := (SymplecticGroup.symplectic_det hh)
  have hk : (residue π 1).mapMatrix (H⁻¹*G) = 1 := by
    rw [map_mul, he, ← map_mul, nonsing_inv_mul H h, map_one]
  have e := hf.1 _ (mul_mem (long_inv_mem hh) hg) hk (H.map (algebraMap O F))
  rwa [← Matrix.map_mul, ← Matrix.mul_assoc, mul_nonsing_inv H h, Matrix.one_mul] at e

theorem PrincipalSection.translate (hf : RamifiedSection π 1 χ f)
    {H : Block n O} (hh : H ∈ symplecticGroup (Fin n) O) :
    PrincipalSection π χ (fun g => f (g * H.map (algebraMap O F))) := by
  refine ⟨?_,fun A B D h x => by dsimp only; rw [Matrix.mul_assoc, hf.2.1 _ _ _ h]⟩
  intro k hk he g
  have h := SymplecticGroup.symplectic_det hh
  have he' : (residue π 1).mapMatrix (H⁻¹ * k * H) = 1 := by
    rw [map_mul, map_mul, he, Matrix.mul_one, ← map_mul, nonsing_inv_mul H h, map_one]
  have e := hf.k1 _ (mul_mem (mul_mem (long_inv_mem hh) hk) hh) he' (g * H.map (algebraMap O F))
  rwa [Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv H h, Matrix.one_mul, Matrix.map_mul, ← Matrix.mul_assoc] at e

abbrev State (π : O) (n : ℕ) := Set.range (fun k : symplecticGroup (Fin n) O =>
  (residue π 1).mapMatrix k.val)

def stateOf (π : O) (k : symplecticGroup (Fin n) O) : State π n :=
  ⟨_,k,rfl⟩

def liftState (i : State π n) : symplecticGroup (Fin n) O := i.property.choose

def stateValues (π : O) (f : Block n F → ℂ) (i : State π n) : ℂ :=
  f ((liftState i).val.map (algebraMap O F))

theorem PrincipalSection.state (hf : PrincipalSection π χ f) (k : symplecticGroup (Fin n) O) :
    stateValues π f (stateOf π k) = f (k.val.map (algebraMap O F)) :=
  hf.congr (liftState (stateOf π k)).property k.property (stateOf π k).property.choose_spec

def stepArgument (F : Type*) [Field F] [Algebra O F] (i : State π n) (X : Sym n (Level π 2)) :=
  (liftState i).val.map (algebraMap O F) *
    unipotent (integralSym F (heckeDigit π X)) * heckeDiag F π n

theorem diag_mem {p : F} (hp : p ≠ 0) :
    fromBlocks (p • 1) 0 0 (p⁻¹ • 1) ∈ symplecticGroup (Fin n) F := by
  simp [SymplecticGroup.fromBlocks_mem_iff, smul_smul, hp]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]

theorem step_decomposition (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (i : State π n) (X : Sym n (Level π 2)) :
    ∃ (j : State π n) (d : F), d ≠ 0 ∧ ∀ (χ : F → ℂ) (f : Block n F → ℂ),
      PrincipalSection π χ f → f (stepArgument F i X) = χ d * stateValues π f j := by
  have hg : stepArgument F i X ∈ symplecticGroup (Fin n) F :=
    mul_mem (mul_mem (SymplecticGroup.map_mem (liftState i).property _)
      (upper_symplectic (integralSym F (heckeDigit π X))))
      (diag_mem ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero))
  obtain ⟨A,B,D,K,h,hK,e⟩ := iwasawa hp ht hg
  refine ⟨stateOf π ⟨K,hK⟩,_,((isUnit_iff_isUnit_det _).mp (long_parabolic_det h)).ne_zero,?_⟩
  intro χ f hf
  rw [e, hf.2 _ _ _ h, hf.state]

variable [Fintype (Level π 2)] [DecidableEq (Level π 2)]

/-- The normalizing factor cancels the left parabolic character when
one pulls a dilation through the long Weyl element. -/
def transfer (π : O) [Fintype (Level π 2)] [DecidableEq (Level π 2)]
    (χ : F → ℂ) (f : Block n F → ℂ) (g : Block n F) :=
  χ ((algebraMap O F π ^ n)⁻¹) * hecke π f g

end RamifiedSiegelSeries.Local
