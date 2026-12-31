module

public import RamifiedSiegelSeries.FlagQuadraticResidue
public import RamifiedSiegelSeries.GlobalSiegelCompletion

/-! # Recover the three individual cusps, with the original coset normalization -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open RamifiedSiegelSeries.Spherical.Flag Complex Elliptic Local Local.PadicModel
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

namespace Coordinates
open Matrix
variable (C : Coordinates p ω) (g : Sp 2 ℝ)

def recovered (s : ℂ) := C.minus g s / delta p s

def continued (i : Fin (2+1)) (s : ℂ) : ℂ :=
  ![(C.plus g s - C.recovered g s) / ((p:ℂ)+p^2), C.mid g s,
    (p * C.plus g s + C.recovered g s) / (1+(p:ℂ))] i / normal p s

theorem continued_meromorphic (i : Fin (2+1)) : Meromorphic (C.continued g i) := by
  have hp : Meromorphic (C.plus g) := fun s => ((C.residue_diff g false true).analyticAt s).meromorphicAt
  have hm : Meromorphic (C.mid g) := fun s => ((C.mid_diff g).analyticAt s).meromorphicAt
  have hn : Meromorphic (C.recovered g) := fun s =>
    ((C.residue_diff g true true).analyticAt s).meromorphicAt.div
      ((delta_diff p).analyticAt s).meromorphicAt
  have hd : Meromorphic (normal p) := fun s => ((normal_diff p C.h2).analyticAt s).meromorphicAt
  unfold continued
  fin_cases i <;> simp <;> fun_prop

omit [Fact p.Prime] in
private theorem nz : 1+(p:ℂ) ≠ 0 := by exact_mod_cast (by omega : 1+p ≠ 0)

private theorem nz' : (p:ℂ)+p^2 ≠ 0 := by
  rw [show (p:ℂ)+p^2 = p*(1+(p:ℂ)) by ring]
  exact mul_ne_zero (pn p) nz

theorem continued_eq (i : Fin (2+1)) {s : ℂ} (hs : s ∈ domain₂) :
    C.continued g i s = levelSeries p ω i g s := by
  have hn := normal_ne p C.even hs
  have hd := delta_ne p hs
  have hr : C.recovered g s = normal p s * (levelSeries p ω 2 g s -
      (p:ℂ)^2 * levelSeries p ω 0 g s) := by
    rw [recovered,C.minus_eq g hs,mul_left_comm, mul_div_cancel_left₀ _ hd]
  apply (div_eq_iff hn).mpr
  fin_cases i
  · change (C.plus g s - C.recovered g s) / _ = levelSeries p ω 0 g s * _
    rw [div_eq_iff nz',C.plus_eq g hs,hr]
    ring
  · exact (C.mid_eq g hs).trans (mul_comm _ _)
  · change (p * C.plus g s + C.recovered g s) / _ = levelSeries p ω 2 g s * _
    rw [div_eq_iff nz,C.plus_eq g hs,hr]
    ring

theorem continued_hasSum (i : Fin (2+1)) {s : ℂ} (hs : s ∈ domain₂) :
    HasSum (fun c : Coset 2 =>
      weight (p:ℤ_[p]) ω i c.out * (volSq c.out g : ℂ)^(-s)) (C.continued g i s) := by
  rw [C.continued_eq g i hs,quadratic_cosets_two i g C.tame C.parity hs]
  refine Summable.hasSum (Summable.of_norm_bounded (continued₂_hasSum g hs).summable.norm ?_)
  intro c
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_norm PadicInt.irreducible_p
    C.tame.unitParameter C.tame.2.1 C.tame.2.2.1 i c.out)

theorem recover_eq {s : ℂ} (hn : normal p s ≠ 0) (hd : delta p s ≠ 0) :
    let v := fun i => C.continued g i s
    normal p s * v 1 = C.mid g s ∧
    normal p s * (v 2 + p * v 0) = C.plus g s ∧
    normal p s * (delta p s * (v 2 - (p:ℂ)^2 * v 0)) = C.minus g s := by
  simp [continued]
  have h₁ := nz (p := p)
  have h₂ := pn p
  rw [show (p:ℂ)+p^2 = p*(1+(p:ℂ)) by ring,recovered]
  refine ⟨mul_div_cancel₀ _ hn,?_,?_⟩ <;> field_simp <;> ring

end Coordinates

end RamifiedSiegelSeries.Spherical.QuadraticTwo
