module

public import RamifiedSiegelSeries.GlobalHeckeChart
public import RamifiedSiegelSeries.GlobalHeckeOrbit

/-!
# From the classical representatives to the local right action

For the action of the same double coset on an induced section we take
the symplectic adjoint of the integral representative. Its product with
the original representative is pI. Left multiplication by diag(p⁻¹I,I)
removes the similitude, allowing the use of a section on Sp.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix

variable {n p j : ℕ} {O F : Type*} [CommRing O] [Field F]

def dual (g : Block n ℤ) : Block n ℤ := -J _ ℤ * gᵀ * J _ ℤ

theorem dual_rep (S : Sym n (ZMod p)) :
    dual (representative S) = fromBlocks ((p:ℤ) • 1) (-(liftSym S).val) 0 1 := by
  simp [dual,J,representative,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_neg,(liftSym S).property.eq]

theorem dual_rep_mul (S : Sym n (ZMod p)) :
    dual (representative S) * representative S = (p:ℤ) • 1 := by
  rw [dual_rep,representative,fromBlocks_multiply]
  conv_rhs => rw [← fromBlocks_one,fromBlocks_smul]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_smul,Matrix.smul_mul,smul_zero,add_zero,zero_add,smul_neg,add_neg_cancel]

theorem mul_dual_rep (S : Sym n (ZMod p)) :
    representative S * dual (representative S) = (p:ℤ) • 1 := by
  rw [dual_rep,representative,fromBlocks_multiply]
  conv_rhs => rw [← fromBlocks_one,fromBlocks_smul]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_neg,Matrix.mul_smul,smul_zero,add_zero,zero_add,neg_zero,neg_add_cancel]

def normalized (p : ℕ) (x : Block n F) (g : Block n ℤ) : Block n F :=
  fromBlocks ((p:F)⁻¹ • 1) 0 0 1 * x * (Int.castRingHom F).mapMatrix (dual g)

def negDigit (S : Sym n (ZMod p)) : Sym n (ZMod p) :=
  ⟨-S.val,S.property.neg⟩

def negLift (O : Type*) [CommRing O] (S : Sym n (ZMod p)) : Sym n O :=
  ⟨-(liftSym S).val.map (Int.castRingHom O), ((liftSym S).property.map _).neg⟩

theorem factor_digit {u : Fˣ} (hu : (u:F) = p) (x : Block n F) (S : Sym n (ZMod p)) :
    normalized p x (representative S) = similitude u⁻¹ x *
      unipotent ⟨(↑u⁻¹:F) • (negLift F S).val, (negLift F S).property.smul _⟩ := by
  have he : (Int.castRingHom F).mapMatrix (dual (representative S)) =
      fromBlocks ((u:F) • 1) (negLift F S).val 0 1 := by
    rw [dual_rep,RingHom.mapMatrix_apply,fromBlocks_map,fromBlocks_inj]
    refine ⟨?_,?_,?_,?_⟩
    · ext i j
      change (((p:ℤ) * (1 : Mat n) i j : ℤ) : F) = _
      simp [hu,Matrix.one_apply]
    · ext i j
      simp [negLift]
    · ext i j
      simp
    · ext i j
      simp [Matrix.one_apply]
  rw [normalized,he,← hu,← fromBlocks_toBlocks x]
  simp [unipotent,similitude_blocks,fromBlocks_multiply,smul_smul]

variable [Algebra O F] {π : O}

theorem normalized_rep (hπ : (p:O) = π) (hu : algebraMap O F π ≠ 0)
    (x : Block n F) (S : Sym n (ZMod p)) :
    normalized p x (representative S) = similitude (Units.mk0 _ hu)⁻¹ x *
      unipotent (fractionSym F π 1 (negLift O S)) := by
  rw [factor_digit (u := Units.mk0 _ hu) (by simp [← hπ])]
  congr 2
  apply Subtype.ext
  ext i j
  simp [fractionSym,negLift]

theorem trim_fraction (h : j ≤ n) (S : Sym n O) :
    trim h (fractionSym F π 1 S) = fractionSym F π 1 (trim h S) := rfl

theorem trim_negLift (h : j ≤ n) (S : Sym n (ZMod p)) :
    trim h (negLift O S) = negLift O (trim h S) := rfl

end RamifiedSiegelSeries.GlobalHecke
