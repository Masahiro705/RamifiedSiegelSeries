module

public import RamifiedSiegelSeries.WeylParity

/-!
# Unit scaling of the Fourier coefficient

Substitution on each finite quotient gives a formula valid on every
truncated integral. Passing to the eventual value gives the same
formula for the stable Fourier coefficient at any complex parameter.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Matrix Filter

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {n r h : ℕ} {f : Block n F → ℂ} {a : ℂ} {ψ : AddChar F ℂ}
    {T : Matrix (Fin n) (Fin n) O}

def symScale (n : ℕ) (u : Oˣ) : Sym n O ≃ Sym n O where
  toFun S := ⟨(u:O) • S.val,S.property.smul _⟩
  invFun S := ⟨(↑u⁻¹:O) • S.val,S.property.smul _⟩
  left_inv S := Subtype.ext (by simp [smul_smul])
  right_inv S := Subtype.ext (by simp [smul_smul])

theorem scale_reduceSym (π : O) (r : ℕ) (u : Oˣ) (S : Sym n O) :
    reduceSym π r (symScale n u S) =
      symScale n (Units.map (residue π r).toMonoidHom u) (reduceSym π r S) := by
  apply Subtype.ext
  ext i j
  simp [symScale]

theorem scale_fractionSym (π : O) (r : ℕ) (u : Oˣ) (S : Sym n O) :
    fractionSym F π r (symScale n u S) =
      symScale n (Units.map (algebraMap O F).toMonoidHom u) (fractionSym F π r S) := by
  apply Subtype.ext
  ext i j
  simp [symScale, mul_left_comm]
  rw [Algebra.smul_def]

variable [IsDomain O] [IsFractionRing O F]

theorem CellLaws.periodSum_unit [Fintype (Level π r)] [DecidableEq (Level π r)]
    (hf : CellLaws π 1 f) (hψ : ConductorZero π ψ) (T : Matrix (Fin n) (Fin n) O)
    (u : Oˣ) (ha : a^2 = 1)
    (hs : ∀ X : Sym n F, f (bigCell ⟨algebraMap O F (u:O) • X.val,X.property.smul _⟩) =
      a * f (bigCell X)) :
    periodSum hψ ((u:O) • T) f r = a * periodSum hψ T f r := by
  let e := symScale n (Units.map (residue π r).toMonoidHom u)
  have hw (S : Sym n (Level π r)) : sectionWeight π f r (e S) = a * sectionWeight π f r S := by
    have he : e S = reduceSym π r (symScale n u (symRep π r S)) := by
      rw [scale_reduceSym, reduceSym_symRep]
    rw [he, hf.sectionWeight_reduce hψ.ne, scale_fractionSym]
    exact hs _
  have hm (S : Sym n (Level π r)) : pair (reduceMatrix π r ((u:O) • T)) S.val =
      pair (reduceMatrix π r T) (e S).val := by
    simp [pair, reduceMatrix, e, symScale, mul_left_comm, mul_assoc]
  rw [periodSum, periodSum, weightedSum, weightedSum, Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ fun S => ?_
  rw [hm, hw, ← mul_assoc, ← mul_assoc, ← sq, ha, one_mul]

variable [IsDiscreteValuationRing O] [Finite (Level π 1)] [MeasurableSpace F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (hψ : ConductorZero π ψ) (hb : PolarBound π h T)
    {ω : F → ℂ} (hω : TameQuadratic π ω)

include hl hv hp hψ hb

theorem CellLaws.stableSeries_unit [MeasurableAdd F]
    (hf : CellLaws π 1 f) (u : Oˣ) (ha : a^2 = 1)
    (hs : ∀ X : Sym n F, f (bigCell ⟨algebraMap O F (u:O) • X.val,X.property.smul _⟩) =
      a * f (bigCell X)) :
    stableSeries π μ ψ ((u:O) • T) f = a * stableSeries π μ ψ T f := by
  classical
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (cutoff h 1 h)] with d hd
  let _ := @Fintype.ofFinite _ (level_finite hp.ne_zero d)
  rw [← eventually_stableSeries hl hv hp hψ (by decide : 0 < 1) hf hb
    (Or.inr (le_refl h)) d hd, truncatedSeries_eq hl hv hψ T hf.1,
    truncatedSeries_eq hl hv hψ _ hf.1, hf.periodSum_unit hψ T u ha hs]

include hω

theorem siegelSeries_unit [MeasurableAdd F] (u : Oˣ) (s : ℂ) (j : Fin (n+1)) :
    siegelSeries π μ ψ ((u:O) • T) ω s j =
      ω (algebraMap O F (u:O))^(n+j.val) * siegelSeries π μ ψ T ω s j := by
  have hm := inverseNorm_spec F hp
  have hf := sectionAt_standard hp hω s j
  refine CellLaws.stableSeries_unit hl hv hp hψ hb hf.1.toSiegel.cellLaws u ?_ ?_
  · rw [← pow_mul, Nat.mul_comm, pow_mul, hω.2.2.1 _ u.isUnit, one_pow]
  intro X
  rw [hf.scale (hω.inducing_tame hp hm n s), centered, inducing_unit hm n s u.isUnit]

end RamifiedSiegelSeries.Local
