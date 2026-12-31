module

public import RamifiedSiegelSeries.FlagArithmeticMinor

/-! # Unimodular coordinates for two binary forms with square determinant -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag.Arithmetic
open Matrix Local Local.PadicModel Elliptic
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

def lin (a b : ZMod p) (t : Prim) : ZMod p := (t.val 0 : ZMod p)*a + t.val 1*b

def rot (p : ℕ) (γ : SL(2,ℤ)) (t : Prim) (i : Fin 2) : ZMod p := ((t.val ᵥ* γ) i : ℤ)

lemma prim_ne (p : ℕ) [Fact p.Prime] (t : Prim) :
    (t.val 0 : ZMod p) ≠ 0 ∨ (t.val 1 : ZMod p) ≠ 0 := by
  obtain ⟨a,b,h⟩ := bezout t
  have h' := congrArg (Int.castRingHom (ZMod p)) h
  by_contra! hz
  simp [hz.1,hz.2] at h'

lemma lin_ne (a b c d : ZMod p) (hd : a*d-b*c ≠ 0) (t : Prim) (h : lin a b t = 0) :
    lin c d t ≠ 0 := by
  intro h'
  unfold lin at h h'
  rcases prim_ne p t with ht|ht
  · apply mul_ne_zero ht hd
    linear_combination d * h - b * h'
  · apply mul_ne_zero ht hd
    linear_combination a * h' - c * h

lemma triangular (a b c d : ZMod p) (hd : a ≠ 0 ∨ b ≠ 0) :
    ∃ (γ : SL(2,ℤ)) (k : ZMod p), k ≠ 0 ∧ ∀ t : Prim,
      lin a b t = k * rot p γ t 0 ∧
      (lin a b t = 0 → k * lin c d t = (a*d-b*c) * rot p γ t 1) := by
  by_cases ha : a = 0
  · subst a
    have hb := hd.resolve_left (not_not.mpr rfl)
    let γ : SL(2,ℤ) := ⟨!![0,-1;1,0],by simp [det_fin_two]⟩
    refine ⟨γ,b,hb,fun t => ?_⟩
    simp [lin,rot,γ,vecMul,dotProduct,Fin.sum_univ_two,mul_comm]
    intro h
    rw [h.resolve_left hb]
    ring
  obtain ⟨r,hr⟩ := ZMod.ringHom_surjective (Int.castRingHom (ZMod p)) (b/a)
  change (r : ZMod p) = _ at hr
  let γ : SL(2,ℤ) := ⟨!![1,0;r,1],by simp [det_fin_two]⟩
  refine ⟨γ,a,ha,fun t => ?_⟩
  simp [lin,rot,γ,vecMul,dotProduct,Fin.sum_univ_two,hr]
  constructor
  · field_simp
  intro h
  linear_combination c * h

lemma triangular_character (a b c d : ZMod p) (hd : legendre p (a*d-b*c) = 1) :
    ∃ (γ : SL(2,ℤ)) (w : ℂ), ‖w‖ ≤ 1 ∧ ∀ t : Prim,
      (lin a b t = 0 ↔ rot p γ t 0 = 0) ∧
      legendre p (lin a b t) = w * legendre p (rot p γ t 0) ∧
      (lin a b t = 0 → lin c d t ≠ 0 ∧
        legendre p (lin c d t) = w * legendre p (rot p γ t 1)) := by
  have hn : a*d-b*c ≠ 0 := by intro h; simp [h] at hd
  have hn' : a ≠ 0 ∨ b ≠ 0 := by by_contra! h; simp [h.1,h.2] at hn
  obtain ⟨γ,k,hk,hγ⟩ := triangular a b c d hn'
  refine ⟨γ,legendre p k,twist_norm_le_one p _ (legendre_mul p) k,fun t => ?_⟩
  obtain ⟨h₁,h₂⟩ := hγ t
  refine ⟨by rw [h₁,mul_eq_zero,or_iff_right hk],by rw [h₁,legendre_mul],fun h => ?_⟩
  refine ⟨lin_ne a b c d hn t h,?_⟩
  have e := congrArg (legendre p) (h₂ h)
  rw [legendre_mul,legendre_mul,hd,one_mul] at e
  rw [← e,← mul_assoc,← legendre_mul,← sq,sym_sq hk,one_mul]

end RamifiedSiegelSeries.Spherical.Flag.Arithmetic
