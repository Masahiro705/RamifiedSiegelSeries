module

public import RamifiedSiegelSeries.HaarExhaustion
public import RamifiedSiegelSeries.LevelCard

/-!
# Absolute convergence from decay on denominator shells

This sufficient bound uses the whole volume of each ball. It makes no
claim about the optimal half-plane of absolute convergence.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory
open scoped ENNReal

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n : ℕ}

def ShellBound (π : O) (f : (Sym2 (Fin n) → F) → ℂ) : Prop :=
  ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ a * (Nat.card (Level π 1) : ℝ)^(n*(n+1)/2) < 1 ∧
    ∀ (r : ℕ) x, x ∈ haarBall F π r n → (∀ s : ℕ, s < r → x ∉ haarBall F π s n) →
      ‖f x‖ ≤ C * a^r

variable [IsDomain O] [MeasurableSpace F] [MeasurableAdd F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]

theorem haarBall_volume {r : ℕ} [Fintype (Level π r)]
    (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1) :
    μ (haarBall F π r n) = ↑((Nat.card (Level π 1)^(n*(n+1)/2))^r) := by
  classical
  unfold haarBall
  rw [fractionalVectors_eq_iUnion, measure_iUnion (residueCell_disjoint hι π r)
    (residueCell_measurable hι hπ hl), tsum_fintype]
  have hc : Fintype.card (Sym2 (Fin n) → Level π r) =
      (Nat.card (Level π 1)^(n*(n+1)/2))^r := by
    rw [← Fintype.card_congr (symEntryEquiv n (Level π r)), card_sym,
      ← Nat.card_eq_fintype_card, level_card hπ, ← pow_mul, ← pow_mul, Nat.mul_comm r]
  simp only [residueCell_volume hι hπ, show μ (integralVectors O F (Sym2 (Fin n))) = 1 from hv,
    Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, mul_one]

variable [∀ r, Fintype (Level π r)]

theorem integrable_of_shellBound (hι : Function.Injective (algebraMap O F)) (hπ : π ≠ 0)
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hden : ∀ z : F, ∃ r : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ r * z)
    {f : (Sym2 (Fin n) → F) → ℂ} (hmes : AEStronglyMeasurable f μ) (hb : ShellBound π f) :
    Integrable f μ := by
  classical
  obtain ⟨C,a,hC,ha,hq,hbound⟩ := hb
  let B := fun r => haarBall F π r n
  let S := fun r => B r \ ⋃ s < r, B s
  have hcover : (⋃ r, S r) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    have hex : ∃ r, x ∈ B r := Set.mem_iUnion.mp (by
      change x ∈ ⋃ r, fractionalVectors F π r (Sym2 (Fin n))
      rw [iUnion_fractionalVectors hden]
      exact Set.mem_univ x)
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    intro hm
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hm
    exact Nat.find_min hex hs hxs
  have hB (r : ℕ) : MeasurableSet (B r) := fractionalVectors_measurable hι hπ hl
  have hS (r : ℕ) : MeasurableSet (S r) :=
    (hB r).diff (MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => hB s)
  have hSB (r : ℕ) : S r ⊆ B r := Set.sdiff_subset
  have hvol (r : ℕ) : μ (B r) ≠ ∞ := by
    dsimp only [B]
    rw [haarBall_volume hι hπ hl hv]
    exact ENNReal.natCast_ne_top _
  have hle (r : ℕ) (x) (hx : x ∈ S r) : ‖f x‖ ≤ C * a^r :=
    hbound r x hx.1 (fun s hs hx' => hx.2 (Set.mem_iUnion₂.mpr ⟨s, hs, hx'⟩))
  have hconst (r : ℕ) : IntegrableOn (fun _ => C * a^r) (S r) μ :=
    integrableOn_const (measure_ne_top_of_subset (hSB r) (hvol r)) eNorm_ne_top
  have hint (r : ℕ) : IntegrableOn f (S r) μ :=
    Integrable.mono' (hconst r) hmes.restrict ((ae_restrict_mem (hS r)).mono (hle r))
  rw [← integrableOn_univ, ← hcover]
  apply integrableOn_iUnion_of_summable_integral_norm hint
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (mul_nonneg ha (pow_nonneg (Nat.cast_nonneg _) _)) hq).mul_left C)
  intro r
  refine (setIntegral_mono_on (Integrable.norm (hint r)) (hconst r) (hS r) (hle r)).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (measureReal_mono (hSB r) (hvol r))
    (mul_nonneg hC (pow_nonneg ha r))).trans ?_
  dsimp only [B]
  rw [measureReal_def, haarBall_volume hι hπ hl hv, ENNReal.toReal_natCast, Nat.cast_pow,
    Nat.cast_pow, mul_pow, mul_comm _ (C * _), mul_assoc]

end RamifiedSiegelSeries.Local
