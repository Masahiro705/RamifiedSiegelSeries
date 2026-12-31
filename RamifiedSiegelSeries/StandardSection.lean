module

public import RamifiedSiegelSeries.SectionRamified
public import RamifiedSiegelSeries.HaarShell

/-!
# The standard sections and the region of absolute convergence

The support condition refers only to P wₜ Γ₀. The bound on the open
cell is derived later. The parameter on the lower diagonal block is χ,
so for the centered parameter one has ‖χ(π)‖ = q^(Re(s)+(n+1)/2).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}

def weyl (R : Type*) [CommRing R] (t : Fin (n+1)) : Block n R :=
  let J := diagonal (fun i : Fin n => if i.val + t.val < n then (0:R) else 1)
  fromBlocks (1-J) (-J) J (1-J)

def InStandardCell (π : O) (t : Fin (n+1)) (g : Block n F) : Prop :=
  ∃ (P Q D : Matrix (Fin n) (Fin n) F) (a b c d : Matrix (Fin n) (Fin n) O),
    fromBlocks P Q 0 D ∈ symplecticGroup (Fin n) F ∧
    fromBlocks a b c d ∈ symplecticGroup (Fin n) O ∧
    (∀ i j, π ∣ c i j) ∧ IsUnit d.det ∧
    g = fromBlocks P Q 0 D * (weyl O t).map (algebraMap O F) *
      (fromBlocks a b c d).map (algebraMap O F)

/-- The special section is normalized on its own Weyl representative and
supported in the associated double coset. -/
def StandardSection (π : O) (χ : F → ℂ) (t : Fin (n+1)) (f : Block n F → ℂ) : Prop :=
  RamifiedSection π 1 χ f ∧ f ((weyl O t).map (algebraMap O F)) = 1 ∧
    ∀ g, f g ≠ 0 → InStandardCell π t g

/-- A multiplicative parameter with unitary restriction to integral units. -/
def UnitParameter (O : Type*) [CommRing O] [Algebra O F] (χ : F → ℂ) : Prop :=
  (∀ x y, χ (x*y) = χ x * χ y) ∧
  ∀ a : O, IsUnit a → ‖χ (algebraMap O F a)‖ = 1

theorem UnitParameter.map_pow (hm : UnitParameter O χ) (h1 : χ 1 = 1) (x : F) (r : ℕ) :
    χ (x^r) = χ x^r := by
  induction r with
  | zero => simp [h1]
  | succ r ih => rw [pow_succ, hm.1, ih, pow_succ]

/-- A sufficient half-plane for convergence. The proof uses the full
volume of each shell and does not require a sharp bound. -/
def AbsoluteRegion (π : O) (n : ℕ) (χ : F → ℂ) : Prop :=
  (Nat.card (Level π 1) : ℝ)^(n*(n+1)/2) < ‖χ (algebraMap O F π)‖

/-- When the section does not vanish, the two bottom blocks are left
multiples of integral matrices by the same matrix D. -/
theorem StandardSection.bottom {t : Fin (n+1)} (hf : StandardSection π χ t f)
    (hm : UnitParameter O χ) {g : Block n F} (hne : f g ≠ 0) :
    ∃ (D : Matrix (Fin n) (Fin n) F) (B E : Matrix (Fin n) (Fin n) O),
      g.toBlocks₂₁ = D * B.map (algebraMap O F) ∧
      g.toBlocks₂₂ = D * E.map (algebraMap O F) ∧ ‖f g‖ = ‖χ D.det‖ := by
  obtain ⟨P,Q,D,a,b,c,d,hp,hk,hc,hd,rfl⟩ := hf.2.2 g hne
  let K := weyl O t * fromBlocks a b c d
  have he :
      fromBlocks P Q 0 D * (weyl O t).map (algebraMap O F) *
          (fromBlocks a b c d).map (algebraMap O F) =
      fromBlocks P Q 0 D * K.map (algebraMap O F) := by
    rw [Matrix.mul_assoc, ← Matrix.map_mul]
  refine ⟨D, K.toBlocks₂₁, K.toBlocks₂₂, ?_, ?_, ?_⟩
  · rw [he, ← fromBlocks_toBlocks K, fromBlocks_map, fromBlocks_multiply, Matrix.zero_mul, zero_add]
    rfl
  · rw [he, ← fromBlocks_toBlocks K, fromBlocks_map, fromBlocks_multiply, Matrix.zero_mul,
      Matrix.zero_mul, zero_add, zero_add]
    rfl
  · have H := hf.1.2.2 _ _ _ _ hk (fun i j => by simpa using hc i j)
    rw [H, hf.1.2.1 _ _ _ hp, hf.2.1, mul_one, norm_mul, hm.2 d.det hd, one_mul]

end RamifiedSiegelSeries.Local
