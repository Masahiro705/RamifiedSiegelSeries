module

public import RamifiedSiegelSeries.GlobalPoissonTwist

/-!
# Entire continuation of the two cusps at prime level

A nontrivial quadratic twist removes both constant terms. We keep
the Gauss factor in the equation instead of choosing its square root.
For an odd character the weight-zero sums vanish by central symmetry.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex Filter Set MeasureTheory
open scoped UpperHalfPlane Topology

structure FourierTwist (p : ℕ) [NeZero p] (χ : ZMod p → ℂ) (G : ℂ) : Prop where
  bound : ∀ a, ‖χ a‖ ≤ 1
  zero : χ 0 = 0
  nonzero : G ≠ 0
  gauss : ∀ k : ℤ, (∑ a, χ a * phase p a k) = χ k * G

variable (p : ℕ) [NeZero p] (χ : ZMod p → ℂ) (z : ℍ)

/-- Completed first cusp, with the first coordinate twisted. -/
def cuspA (s : ℂ) := (p:ℂ)^(-s) * mellin (scaled z (leftTwist p χ) p) s

/-- Completed second cusp, with the second coordinate twisted. -/
def cuspB (s : ℂ) := mellin (twisted (dilate p z) (rightTwist p χ)) s

variable {p χ} {G : ℂ} (h : FourierTwist p χ G)
namespace FourierTwist

def pair (h : FourierTwist p χ G) : WeakFEPair ℂ where
  f := scaled z (leftTwist p χ) p
  g := twisted (dilate p z) (rightTwist p χ)
  k := 1
  ε := (p:ℂ)/G
  f₀ := 0
  g₀ := 0
  hf_int := (scaled_continuous z (a := leftTwist p χ) (fun _ => h.bound _)
    (Nat.cast_pos.mpr (NeZero.pos p))).locallyIntegrableOn measurableSet_Ioi
  hg_int := (twisted_continuous (dilate p z) (a := rightTwist p χ)
    (fun _ => h.bound _)).locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne p)) h.nonzero
  h_feq t ht := by
    have ht' : 0 < t := ht
    have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    have he := twisted_inversion p z h.bound h.gauss (mul_pos hp ht')
    rw [mul_div_cancel_left₀ _ hp.ne',ofReal_mul,ofReal_natCast] at he
    rw [scaled,show 1 / t / (p:ℝ) = 1 / (p*t) by field_simp,he,Real.rpow_one,smul_eq_mul]
    field_simp [h.nonzero,show (p:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne p)]
  hf_top b := by
    simp only [sub_zero]
    exact scaled_decay _ (a := leftTwist p χ) (fun _ => h.bound _)
      (Nat.cast_pos.mpr (NeZero.pos p)) (by simp [leftTwist,h.zero]) b
  hg_top b := by
    have he : scaled (dilate p z) (rightTwist p χ) 1 = twisted (dilate p z) (rightTwist p χ) := by
      funext t
      rw [scaled,div_one]
    simpa only [he,sub_zero] using scaled_decay (dilate p z)
      (a := rightTwist p χ) (fun _ => h.bound _) zero_lt_one (by simp [rightTwist,h.zero]) b

include h

theorem strong : IsStrongFEPair (h.pair z) := ⟨rfl,rfl⟩

theorem cuspA_diff : Differentiable ℂ (cuspA p χ z) :=
  (differentiable_id.neg.const_cpow (.inl (Nat.cast_ne_zero.mpr (NeZero.ne p)))).mul
    (by have hd := (h.strong z).differentiable_Λ; rw [(h.strong z).Λ_eq] at hd; exact hd)

theorem cuspB_diff : Differentiable ℂ (cuspB p χ z) :=
  by
    have hd := (h.strong z).symm.differentiable_Λ
    rw [(h.strong z).symm_Λ_eq] at hd
    exact hd

theorem cuspA_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v => leftTwist p χ v * term z s v) (cuspA p χ z s) := by
  simpa only [cuspA,ofReal_natCast] using scaled_mellin z (a := leftTwist p χ)
    (fun _ => h.bound _) (Nat.cast_pos.mpr (NeZero.pos p)) (by simp [leftTwist,h.zero]) hs

theorem cuspB_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v => rightTwist p χ v * term (dilate p z) s v) (cuspB p χ z s) :=
  twisted_mellin _ (a := rightTwist p χ) (fun _ => h.bound _) (by simp [rightTwist,h.zero]) hs

theorem reflection (s : ℂ) : G * cuspA p χ z (1-s) = (p:ℂ)^s * cuspB p χ z s := by
  have he := (h.pair z).functional_equation s
  rw [(h.strong z).Λ_eq,(h.strong z).symm_Λ_eq] at he
  have hh : mellin (scaled z (leftTwist p χ) p) (1-s) =
      (p:ℂ)/G * cuspB p χ z s := by simpa [pair,cuspB] using he
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [cuspA,hh,neg_sub,cpow_sub _ _ hp,cpow_one]
  field_simp [h.nonzero]

end FourierTwist
end RamifiedSiegelSeries.Elliptic
