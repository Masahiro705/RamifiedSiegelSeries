module

public import RamifiedSiegelSeries.GlobalHeckeOrbit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The normalized slash action of the integral U(p) double coset

The slash operator is computed at representatives of similitude p.
Automorphy is required only at the finitely many evaluation points.
The formulas use the full ambient space of complex matrices.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Matrix Local Finset

abbrev Point (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev emb := (Int.castRingHom ℂ)

variable {n p : ℕ}

def top (g : Block n ℤ) (Z : Point n) : Point n :=
  emb.mapMatrix g.toBlocks₁₁ * Z + emb.mapMatrix g.toBlocks₁₂

def bot (g : Block n ℤ) (Z : Point n) : Point n :=
  emb.mapMatrix g.toBlocks₂₁ * Z + emb.mapMatrix g.toBlocks₂₂

def action (g : Block n ℤ) (Z : Point n) : Point n := top g Z * (bot g Z)⁻¹

def shift (Z : Point n) (S : Sym n (ZMod p)) : Point n :=
  (p:ℂ)⁻¹ • (Z + emb.mapMatrix (liftSym S).val)

def slash (p : ℕ) (k : ℤ) (f : Point n → ℂ) (g : Block n ℤ) (Z : Point n) : ℂ :=
  (p:ℂ)^((n:ℂ)*k/2) * (bot g Z).det^(-k) * f (action g Z)

def summand (ψ : ZMod p →* ℂ) (k : ℤ) (f : Point n → ℂ) (Z : Point n) (g : Block n ℤ) : ℂ :=
  ψ ((red p) g.toBlocks₁₁.det) * slash p k f g Z

def AutomorphicAt (ψ : ZMod p →* ℂ) (k : ℤ) (f : Point n → ℂ) (Z : Point n) : Prop :=
  ∀ h, Gamma p h → (bot h Z).det^(-k) * f (action h Z) = ψ ((red p) h.toBlocks₂₂.det) * f Z

theorem top_rep (Z : Point n) (S : Sym n (ZMod p)) :
    top (representative S) Z = Z + emb.mapMatrix (liftSym S).val := by
  rw [top,representative,toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,map_one,Matrix.one_mul]

theorem bot_rep (Z : Point n) (S : Sym n (ZMod p)) :
    bot (representative S) Z = (p:ℂ) • (1 : Point n) := by
  rw [bot,representative,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,map_zero,
    Matrix.zero_mul,zero_add]
  have hh : emb.mapMatrix ((p:ℤ) • (1 : Mat n)) = emb (p:ℤ) • emb.mapMatrix (1 : Mat n) :=
    Matrix.map_smulₛₗ emb emb _ (fun _ => map_mul emb _ _) _
  rw [hh,map_one,Int.coe_castRingHom,Int.cast_natCast]

theorem Gamma.det (ψ : ZMod p →* ℂ) {h : Block n ℤ} (hh : Gamma p h) :
    ψ ((red p) h.toBlocks₁₁.det) * ψ ((red p) h.toBlocks₂₂.det) = 1 := by
  rw [← fromBlocks_toBlocks h] at hh
  have he := congrArg Matrix.det hh.left_inverse
  rw [Matrix.det_mul,← RingHom.map_det,← RingHom.map_det,det_transpose,det_one] at he
  rw [← map_mul,mul_comm,he,map_one]

theorem product_rep (h : Block n ℤ) (S : Sym n (ZMod p)) (Z : Point n) :
    top (h * representative S) Z =
      emb.mapMatrix h.toBlocks₁₁ * (Z + emb.mapMatrix (liftSym S).val) +
        (p:ℂ) • emb.mapMatrix h.toBlocks₁₂ ∧
    bot (h * representative S) Z =
      emb.mapMatrix h.toBlocks₂₁ * (Z + emb.mapMatrix (liftSym S).val) +
        (p:ℂ) • emb.mapMatrix h.toBlocks₂₂ := by
  have hs (A : Mat n) : emb.mapMatrix ((p:ℤ) • A) = (p:ℂ) • emb.mapMatrix A := by
    ext i j
    change ((↑((p:ℤ)*A i j)) : ℂ) = (p:ℂ) * (A i j:ℂ)
    rw [Int.cast_mul,Int.cast_natCast]
  rw [← fromBlocks_toBlocks h]
  simp only [top,bot,representative,fromBlocks_multiply, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂, Matrix.mul_one,
    Matrix.mul_smul,Matrix.mul_zero,add_zero,map_add,map_mul,hs,Matrix.mul_add,add_assoc,
    and_self]

variable [NeZero p]

theorem action_rep (Z : Point n) (S : Sym n (ZMod p)) :
    action (representative S) Z = shift Z S := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  let _ := invertibleOfNonzero hp
  rw [action,top_rep,bot_rep,Matrix.inv_smul _ _ (by rw [det_one]; exact isUnit_one),
    invOf_eq_inv,Matrix.mul_smul,shift]
  simp

theorem slash_product (ψ : ZMod p →* ℂ) (k : ℤ) (f : Point n → ℂ)
    (Z : Point n) (S : Sym n (ZMod p)) (ha : AutomorphicAt ψ k f (shift Z S))
    (h : Block n ℤ) (hh : Gamma p h) :
    summand ψ k f Z (h * representative S) = summand ψ k f Z (representative S) := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have htop : top (h * representative S) Z = (p:ℂ) • top h (shift Z S) := by
    rw [(product_rep h S Z).1,top,shift,Matrix.mul_smul,smul_add,smul_smul,mul_inv_cancel₀ hp,one_smul]
  have hbot : bot (h * representative S) Z = (p:ℂ) • bot h (shift Z S) := by
    rw [(product_rep h S Z).2,bot,shift,Matrix.mul_smul,smul_add,smul_smul,mul_inv_cancel₀ hp,one_smul]
  have hact : action (h * representative S) Z = action h (shift Z S) := by
    rw [action,htop,hbot,← Matrix.mul_one (bot h (shift Z S)),← Matrix.mul_smul,
      Matrix.mul_inv_rev]
    have hi : ((p:ℂ) • (1 : Point n))⁻¹ = (p:ℂ)⁻¹ • (1 : Point n) := by
      let _ := invertibleOfNonzero hp
      rw [Matrix.inv_smul _ _ (by rw [det_one]; exact isUnit_one),invOf_eq_inv]
      simp
    rw [hi,← Matrix.mul_assoc, Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
      smul_smul,mul_inv_cancel₀ hp,one_smul,action]
  have hb : (h * representative S).toBlocks₁₁ = h.toBlocks₁₁ := by
    rw [← fromBlocks_toBlocks h]
    simp [representative,fromBlocks_multiply]
  rw [summand,summand,slash,slash,hb,hact,hbot,det_smul,Fintype.card_fin,
    action_rep,bot_rep,det_smul,Fintype.card_fin,det_one,mul_one,
    show (representative S).toBlocks₁₁ = 1 from rfl,det_one,map_one,map_one,one_mul,mul_zpow]
  calc
    _ = (p:ℂ)^((n:ℂ)*k/2) * ((p:ℂ)^n)^(-k) * ψ ((red p) h.toBlocks₁₁.det) *
          ((bot h (shift Z S)).det^(-k) * f (action h (shift Z S))) := by ring
    _ = _ := by rw [ha h hh,← mul_assoc, mul_assoc _ (ψ ((red p) h.toBlocks₁₁.det)),
      Gamma.det ψ hh,mul_one]

/-- Normalized weighted sum over the actual finite quotient. -/
def operator (r : Orbits p n → Block n ℤ) (ψ : ZMod p →* ℂ)
    (k : ℤ) (f : Point n → ℂ) (Z : Point n) : ℂ :=
  (p:ℂ)^((n:ℂ)*k/2 - ((n*(n+1)/2 : ℕ):ℂ)) * ∑ o, summand ψ k f Z (r o)

/-- The upper-digit averaging operator. -/
def average (p : ℕ) [NeZero p] (f : Point n → ℂ) (Z : Point n) : ℂ :=
  (∑ S : Sym n (ZMod p), f (shift Z S)) / (p:ℂ)^(n*(n+1)/2)

theorem weight_cancel (n : ℕ) (k : ℤ) (p : ℕ) [NeZero p] :
    (p:ℂ)^((n:ℂ)*k/2 - ((n*(n+1)/2 : ℕ):ℂ)) * ((p:ℂ)^((n:ℂ)*k/2) *
      ((p:ℂ)^n)^(-k)) = ((p:ℂ)^(n*(n+1)/2))⁻¹ := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Complex.cpow_sub _ _ hp,Complex.cpow_natCast, zpow_neg,
    ← zpow_natCast (p:ℂ) n,← zpow_mul,← Complex.cpow_intCast]
  push_cast
  rw [show (p:ℂ)^((n:ℂ)*k) = (p:ℂ)^((n:ℂ)*k/2) * (p:ℂ)^((n:ℂ)*k/2) by
    rw [← Complex.cpow_add _ _ hp];congr 1;ring]
  have hc := Complex.cpow_ne_zero_iff.mpr (Or.inl hp : (p:ℂ) ≠ 0 ∨ ((n:ℂ)*k/2) = 0)
  field_simp

theorem summand_rep (ψ : ZMod p →* ℂ) (k : ℤ) (f : Point n → ℂ) (Z : Point n)
    (S : Sym n (ZMod p)) :
    summand ψ k f Z (representative S) =
      ((p:ℂ)^((n:ℂ)*k/2) * ((p:ℂ)^n)^(-k)) * f (shift Z S) := by
  rw [summand,slash,action_rep,bot_rep,det_smul,Fintype.card_fin,det_one,mul_one,
    show (representative S).toBlocks₁₁ = 1 from rfl,det_one,map_one,map_one,one_mul]

theorem operator_average (r : Orbits p n → Block n ℤ) (hr : ∀ o, r o ∈ o.val)
    (ψ : ZMod p →* ℂ) (k : ℤ) (f : Point n → ℂ) (Z : Point n)
    (ha : ∀ S : Sym n (ZMod p), AutomorphicAt ψ k f (shift Z S)) :
    operator r ψ k f Z = average p f Z := by
  rw [operator, sum_orbits r hr _ (fun h hh S => slash_product ψ k f Z S (ha S) h hh)]
  simp_rw [summand_rep]
  rw [← Finset.mul_sum,← mul_assoc,weight_cancel,average,div_eq_inv_mul]

theorem operator_canonical (ψ : ZMod p →* ℂ) (k : ℤ) (f : Point n → ℂ) (Z : Point n) :
    operator canonical ψ k f Z = average p f Z := by
  have he := Equiv.sum_comp (orbitEquiv p n).symm (fun S => summand ψ k f Z (representative S))
  rw [operator,show ∑ o, summand ψ k f Z (canonical o) =
    ∑ S : Sym n (ZMod p), summand ψ k f Z (representative S) from he]
  simp_rw [summand_rep]
  rw [← Finset.mul_sum,← mul_assoc,weight_cancel,average,div_eq_inv_mul]

end RamifiedSiegelSeries.GlobalHecke
