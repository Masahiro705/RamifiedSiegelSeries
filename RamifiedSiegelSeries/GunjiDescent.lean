module

public import RamifiedSiegelSeries.GunjiDifferences

/-!
# Local degree descent from the reflected difference

The reflected argument in degree m+1 for σ is also the reflected
argument in degree m for σ−1. Apply the forward two-step formula on
both sides and eliminate the scalar via the zeroth and last channels.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory Filter Gunji
open scoped Topology

variable {m e : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin (m+1)) → F)} [μ.IsAddLeftInvariant]
    {ν : Measure (Sym2 (Fin m) → F)} [ν.IsAddLeftInvariant]
    {ω : F → ℂ} {β z : ℂ} {ψ : AddChar F ℂ}
    {A : Fin m → ℕ} {α : Fin m → O} {a : O}
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e)
    [MeasurableMul₂ F] [MeasurableNeg F] [MeasurableSingletonClass F]
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β^2 = ω (-1)/(Nat.card (Level π 1) : ℂ))

include hl hv hl' hv' hp ht hψ hω hz hα ha hA hsq hβ

set_option maxHeartbeats 1600000 in
theorem completed_descent (s : ℂ) :
    let q : ℂ := Nat.card (Level π 1)
    let H := fun d => completedSeries π μ ψ (raiseForm π A α a d) ω β
    let L := completedSeries π ν ψ (diagonal (diagonalData π A α)) ω β
    ∀ᶠ σ in 𝓝[≠] s,
      let X := gunjiX π σ
      let w := q^(m+2)/X^2
      H (e+2) σ 0 = w * H e σ 0 ∧
      gamma q (gunjiX π (σ-1)) β m ≠ 0 ∧
      ∀ i : Fin (m+1),
        (H (e+2) σ i.succ - w * H e σ i.succ) * gamma q (gunjiX π (σ-1)) β m =
          (1-w) * gamma q X β (m+1) * L (σ-1) i := by
  intro q H L
  let D := diagonal (diagonalData π A α)
  have hπ := hsq _ hψ.map_ne
  have hD : PolarBound π e D := PolarBound.diag_of_dvd ht (fun i =>
    (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hA i)) _))
  have hL := completedSeries_reflected hl' hv' hp ht hω hsq hβ hψ (hD.det_ne_zero hp.ne_zero)
  have hH (d : ℕ) : ∀ᶠ σ in 𝓝[≠] s,
      Reflected (H d σ) (H d ((↑(m+1 : ℕ) : ℂ)+1-σ)) := by
    have hd : PolarBound π (d+e) (raiseForm π A α a d) := by
      apply PolarBound.diag_of_dvd ht
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact ha.dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (by omega)) _)
      | succ i =>
        rw [Fin.cons_succ]
        exact (hα i).dvd_mul_right.mp (mul_dvd_mul_right
          (pow_dvd_pow π (show A i ≤ d+e by have := hA i; omega)) _)
    exact completedSeries_reflected hl hv hp ht hω hsq hβ hψ (hd.det_ne_zero hp.ne_zero) s
  have hm := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hplus : ∀ᶠ σ in 𝓝[≠] s, q^(m+2)/(gunjiX π σ)^2 + 1 ≠ 0 := by
    filter_upwards [(tendsto_sub_punctured s (((↑(m+1 : ℕ) : ℂ)+1)/2)).eventually
      (cPoch_spectralU_ne hm (center (m+1) s) (-1) 1 1)] with t ht'
    rw [gunjiX_sq π t (m+1),show q^(m+2)/(q^(m+2)*spectralU π (center (m+1) t)) =
      (spectralU π (center (m+1) t))⁻¹ by field_simp]
    simpa [center,cPoch,Normalization.poch,div_eq_mul_inv,add_comm] using ht'
  filter_upwards [hH e,hH (e+2),hH (e+2+2),hL s,
    (tendsto_sub_punctured s 1).eventually (hL (s-1)),
    gunjiStep_ne (A := A) hp hψ hω hz hα ha e s,hplus] with t h1 h2 h3 h4 h5 hc hw
  let y := (↑(m+1 : ℕ) : ℂ)+1-t
  let w := q^(m+2)/(gunjiX π t)^2
  let c := gunjiStep hψ ω z A α a
  have hr : Reflected (L (t-1)) (L y) := by
    rw [show y = (m:ℂ)+1-(t-1) by unfold y; push_cast; ring]
    exact h5
  have hlst (d : ℕ) (x : ℂ) : H d x (Fin.last (m+1)) = H e x (Fin.last (m+1)) := by
    simp only [H,completedSeries_last hl hv hp hω hψ]
  have hh (x : ℂ) (i : Fin (m+1)) :
      H (e+2) x i.castSucc - H e x i.castSucc = c e x * L x i :=
    completed_two_step hl hv hl' hv' hp ht hψ hω hz hα ha hA hπ β x i
  have hh' (x : ℂ) :
      H (e+2+2) x 0 - H (e+2) x 0 =
        (q^(m+2)/(gunjiX π x)^2) * (H (e+2) x 0 - H e x 0) := by
    have hA' (i) : A i ≤ e+2 := (hA i).trans (by omega)
    rw [← Fin.castSucc_zero (n := m+1),hh]
    have h := completed_two_step hl hv hl' hv' hp ht hψ hω hz hα ha hA' hπ β x 0
    rw [gunjiStep_add_two hψ hz hπ hA] at h
    exact h.trans (by rw [mul_comm (c e x),mul_assoc])
  have hrev : w * (H (e+2+2) y 0 - H (e+2) y 0) = H (e+2) y 0 - H e y 0 := by
    have hx := gunjiX_ne_zero π t
    have hy : gunjiX π y = q^(m+2)/gunjiX π t := gunjiX_reflect π t (m+1)
    rw [hh',hy,← mul_assoc,show w * (q^(m+2) / (q^(m+2)/gunjiX π t)^2) = 1 by
      unfold w; field_simp,one_mul]
  have hd : H (e+2) t 0 - H e t 0 ≠ 0 := by
    rw [← Fin.castSucc_zero (n := m+1),hh]
    exact mul_ne_zero hc h4.first
  have hs := zeroth_scaling h1 h2 h3 (hlst _ t) (hlst _ y) (hlst _ t) (hlst _ y)
    hw hd (hh' t) hrev
  have hlower : L (t-1) (Fin.last m) = gamma q (gunjiX π (t-1)) β m :=
    completedSeries_last hl' hv' hp hω hψ D β _
  have hupper : H e t (Fin.last (m+1)) = gamma q (gunjiX π t) β (m+1) :=
    completedSeries_last hl hv hp hω hψ _ β _
  refine ⟨hs.2,hlower ▸ hr.1,fun i => ?_⟩
  rw [← hlower,← hupper]
  exact reflected_descent h1 h2 hr (hlst _ t) hs.1 (hh y) i

end RamifiedSiegelSeries.Local
