module

public import RamifiedSiegelSeries.TrivialHasseMatrix
public import RamifiedSiegelSeries.TrivialOrdinary
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Trivial-character recursion with intrinsic p-adic Hasse coefficients -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse.Trivial
open Local Local.PadicModel Insertion Filter Matrix
open scoped Topology

variable {p m e : ℕ} [Fact p.Prime]

variable {ψ : AddChar ℚ_[p] ℂ} {A : Fin m → ℕ} {α : Fin m → ℤ_[p]} {a : ℤ_[p]}

abbrev standard (ψ : AddChar ℚ_[p] ℂ) (T : Matrix (Fin m) (Fin m) ℤ_[p]) :=
  uncenteredSeries (p:ℤ_[p]) (measure p m) ψ T 1

abbrev characteristic (ψ : AddChar ℚ_[p] ℂ) (T : Matrix (Fin m) (Fin m) ℤ_[p]) :=
  Local.Trivial.characteristicSeries (p:ℤ_[p]) (measure p m) ψ T

theorem characteristic_last (hψ : ConductorZero (p:ℤ_[p]) ψ)
    (T : Matrix (Fin m) (Fin m) ℤ_[p]) (σ : ℂ) :
    characteristic ψ T σ (Fin.last m) =
      Gunji.Trivial.B p ((p:ℂ)^σ) m (Fin.last m) (Fin.last m) := by
  have h := Local.Trivial.siegelSeries_last (haarLattice_measurable m (integer_open p))
    (volume p m) PadicInt.irreducible_p hψ T (center m σ)
  rw [characteristic,Local.Trivial.characteristicSeries,Matrix.mulVec,dotProduct,
    Finset.sum_eq_single (Fin.last m)]
  · rw [uncenteredSeries,h,mul_one,gunjiX,residue_card]
  · intro i _ hi
    have hi' : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hi
    rw [Gunji.Trivial.B_upper _ _ _ _ hi',zero_mul]
  · simp

variable (h2 : p ≠ 2) (hψ : ConductorZero (p:ℤ_[p]) ψ)
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e)
include h2 hψ hα ha hA

/-- The exact difference for both choices of basis, at all complex arguments
including the zeros of the apparent denominator. The index m+1 uses zero
extension on the lower-dimensional side. -/
theorem two_step (σ : ℂ) :
    let T := diagonal (diagonalData (p:ℤ_[p]) A α)
    let R := raiseForm (p:ℤ_[p]) A α a
    let H := regularStep A α a e σ
    ∀ i : Fin (m+2),
      standard ψ (R (e+2)) σ i - standard ψ (R e) σ i =
        H * Fin.lastCases 0 (standard ψ T σ) i ∧
      characteristic ψ (R (e+2)) σ i - characteristic ψ (R e) σ i =
        H * Fin.lastCases 0 (characteristic ψ T σ) i := by
  intro T R H i
  have hp := PadicInt.irreducible_p (p := p)
  have ht := two_unit p h2
  have hl := haarLattice_measurable (m+1) (integer_open p)
  have hv := volume p (m+1)
  have hl' := haarLattice_measurable m (integer_open p)
  have hv' := volume p m
  obtain ⟨ω,hω,hsq,hπ⟩ := exists_tameQuadratic ℚ_[p] hp ht
  cases i using Fin.lastCases with
  | last =>
    have h (j : ℕ) : standard ψ (R j) σ (Fin.last (m+1)) = 1 :=
      Local.Trivial.siegelSeries_last hl hv hp hψ _ _
    rw [h,h,characteristic_last hψ,characteristic_last hψ]
    simp
  | cast i =>
    rw [Fin.lastCases_castSucc,Fin.lastCases_castSucc]
    unfold H
    rw [← gunjiStep_regular h2 hψ hω hα ha (by simpa using hπ) hA]
    exact ⟨Local.Trivial.siegel_two_step hp ht hψ hω (sqrt_sq p) hα ha hsq hπ
      hl hv hl' hv' hA σ i,Local.Trivial.characteristic_two_step hp ht hψ hω
      (sqrt_sq p) hα ha hsq hπ hl hv hl' hv' hA σ i⟩

/-- Gunji's Theorems 4.1 and 4.3 in the basis of characteristic sections.
The p-adic conic formula involves no choice of auxiliary character. -/
theorem conic_recursion (s : ℂ) :
    let T := diagonal (diagonalData (p:ℤ_[p]) A α)
    let R := raiseForm (p:ℤ_[p]) A α a
    let S := fun j => characteristic ψ (R j)
    let L := characteristic ψ T
    ∀ᶠ σ in 𝓝[≠] s,
      let X := (p:ℂ)^σ
      let H := conicStep A α a e σ
      X^2 ≠ (p:ℂ)^(m+2) ∧ denominator A α a e σ ≠ 0 ∧
      ∀ i : Fin (m+2),
        S (e+2) σ i - S e σ i = H * Fin.lastCases 0 (L σ) i ∧
        S e σ i = ((X^2-(p:ℂ)^(i.val+1)) * Fin.cases 0 (L (σ-1)) i -
          X^2 * H * Fin.lastCases 0 (L σ) i) / (X^2-(p:ℂ)^(m+2)) := by
  intro T R S L
  have hp := PadicInt.irreducible_p (p := p)
  have ht := two_unit p h2
  obtain ⟨ω,hω,hsq,hπ⟩ := exists_tameQuadratic ℚ_[p] hp ht
  have hl := haarLattice_measurable (m+1) (integer_open p)
  have hv := volume p (m+1)
  have hl' := haarLattice_measurable m (integer_open p)
  have hv' := volume p m
  filter_upwards [denominator_ne A α a e s,Local.Trivial.characteristic_recursion hl hv hl' hv'
    hp ht hψ hω hsq hπ (sqrt_sq p) hα ha hA s] with σ hd hr
  intro X H
  simp only [gunjiStep_regular h2 hψ hω hα ha (by simpa using hπ) hA,
    regularStep_eq_conicStep h2 hα ha hd,gunjiX,residue_card] at hr
  refine ⟨hr.1,hd,fun i => ⟨?_,hr.2 i⟩⟩
  unfold H
  rw [← regularStep_eq_conicStep h2 hα ha hd]
  exact (two_step h2 hψ hα ha hA σ i).2

/-- Intrinsic matrix statement of the two characteristic identities. -/
theorem matrix_recursion (s : ℂ) :
    let T := diagonal (diagonalData (p:ℤ_[p]) A α)
    let R := raiseForm (p:ℤ_[p]) A α a
    let S := fun j => characteristic ψ (R j)
    let L := characteristic ψ T
    ∀ᶠ σ in 𝓝[≠] s,
      let X := (p:ℂ)^σ
      let H := matrixStep T (R e) σ
      X^2 ≠ (p:ℂ)^(m+2) ∧
      ∀ i : Fin (m+2),
        S (e+2) σ i - S e σ i = H * Fin.lastCases 0 (L σ) i ∧
        S e σ i = ((X^2-(p:ℂ)^(i.val+1)) * Fin.cases 0 (L (σ-1)) i -
          X^2 * H * Fin.lastCases 0 (L σ) i) / (X^2-(p:ℂ)^(m+2)) := by
  intro T R S L
  filter_upwards [conic_recursion h2 hψ hα ha hA s] with σ h
  intro X H
  unfold H T R
  rw [matrixStep_eq h2 A hα ha e σ]
  exact ⟨h.1,h.2.2⟩

/-- Descent for the generating polynomial of standard sections at every parameter,
using only the conic Hasse coefficient and no auxiliary character. -/
theorem rank_descent (σ Y : ℂ) :
    let T := diagonal (diagonalData (p:ℤ_[p]) A α)
    let R := raiseForm (p:ℤ_[p]) A α a e
    let t := (p:ℂ)^(-σ)
    let S := Local.Trivial.rankSum (standard ψ R σ)
    let L := fun u => Local.Trivial.rankSum (standard ψ T u)
    (1-(p:ℂ)^(m+2)*t^2)*S Y + regularStep A α a e σ*Y*L σ Y =
      (1-t*Y)*(1+(p:ℂ)*t*Y)*L (σ-1) Y +
        (p:ℂ)^(m+1)*t^2*(Y-1)*(Y+p)*L (σ-1) (Y/p) := by
  have hp := PadicInt.irreducible_p (p := p)
  have ht := two_unit p h2
  obtain ⟨ω,hω,hsq,hπ⟩ := exists_tameQuadratic ℚ_[p] hp ht
  have hl := haarLattice_measurable (m+1) (integer_open p)
  have hv := volume p (m+1)
  have hl' := haarLattice_measurable m (integer_open p)
  have hv' := volume p m
  have h := Local.Trivial.rank_descent_all hl hv hl' hv' hp ht hψ hω hsq hπ
    (sqrt_sq p) hα ha hA σ Y
  simpa only [Local.Trivial.descent,Local.Trivial.scale,
    gunjiStep_regular h2 hψ hω hα ha (by simpa using hπ) hA,seriesParams,
    Params.q,sqrt_sq,residue_card,standard] using h

omit h2 hψ hα ha hA in
theorem regularStep_entire (A : Fin m → ℕ) (α : Fin m → ℤ_[p]) (a : ℤ_[p]) (e : ℕ) :
    Differentiable ℂ (regularStep A α a e) := by
  have ht : Differentiable ℂ (fun s : ℂ => (p:ℂ)^(-s)) :=
    differentiable_id.neg.const_cpow (.inl (Nat.cast_ne_zero.mpr (NeZero.ne p)))
  unfold regularStep evenFactor oddFactor
  dsimp only
  split_ifs <;> fun_prop

end RamifiedSiegelSeries.Hasse.Trivial
