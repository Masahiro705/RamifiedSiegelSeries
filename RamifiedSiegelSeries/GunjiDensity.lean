module

public import RamifiedSiegelSeries.GunjiRank
public import RamifiedSiegelSeries.PartitionComparison

/-!
# From finite representation numbers to the partition expansion

The partial sum is a restriction of the finite Fourier sum to a stratum
over the quotient ring. The full density and all its partial sums stabilize
as soon as the level exceeds the polar bound. On diagonal input they are
given explicitly by the rank generating function and its coefficients,
with the corresponding powers of the rank-one Gauss sum.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion
open scoped Classical

variable {n r h : ℕ}

/-- The Fourier sum restricted to the stratum of `n-t` nonzero pivots. -/
def gunjiPartial {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (φ : AddChar R ℂ) (π : R) (C : Matrix (Fin n) (Fin n) R) (a : ℕ) (t : Fin (n+1)) : ℂ :=
  ∑ S : Sym n R with GunjiRank S (n-t.val), gunjiWeight φ π a S * φ (-pair C S.val)

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {χ : F → ℂ} {ψ : AddChar F ℂ} [∀ k, Fintype (Level π k)]
    (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (hχ : TameQuadratic π χ) (a : ℕ)
    (hv : (χ (algebraMap O F π))⁻¹ = (Nat.card (Level π 1) : ℂ)⁻¹ ^ (a+1))

include hp ht hχ hv

theorem gunjiDensity_generator (C : Matrix (Fin n) (Fin n) O) (r : ℕ) :
    gunjiDensity (residue π r π) (reduceMatrix π r C) a =
      periodSum hψ C (generator π χ (rankOneGauss hψ χ (-1)) n) r := by
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have hφ : Primitive (hψ.level r) := by
    cases r with
    | zero => exact fun x hx => (hx ((levelZero_subsingleton π).elim x 0)).elim
    | succ r => exact hψ.primitive hm r
  rw [gunji_density_fourier hφ,periodSum]
  exact congrArg (weightedSum _ _) (funext (gunji_weight hp ht hψ hχ a hv))

theorem gunjiPartial_periodSum (C : Matrix (Fin n) (Fin n) O) (r : ℕ) (t : Fin (n+1)) :
    gunjiPartial (hψ.level r) (residue π r π) (reduceMatrix π r C) a t =
      rankOneGauss hψ χ (-1)^(n-t.val) * periodSum hψ C (standardSection π χ t) r := by
  rw [gunjiPartial,sum_filter,periodSum,weightedSum,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [gunji_weight hp ht hψ hχ a hv,← mul_assoc,← GunjiRank.mask hp ht hχ,ite_mul,zero_mul]

theorem gunjiDensity_sum_partials (C : Matrix (Fin n) (Fin n) O) (r : ℕ) :
    gunjiDensity (residue π r π) (reduceMatrix π r C) a =
      ∑ t, gunjiPartial (hψ.level r) (residue π r π) (reduceMatrix π r C) a t := by
  rw [gunjiDensity_generator hp ht hψ hχ a hv]
  simp only [gunjiPartial_periodSum hp ht hψ hχ a hv,periodSum,weightedSum,
    sectionWeight,generator,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

omit hχ hv in
private theorem stable_period {C : Matrix (Fin n) (Fin n) O} {f : Block n F → ℂ}
    (hf : RamifiedSection π 1 χ f) (hb : PolarBound π h C) (hr : h < r) :
    periodSum hψ C f r = periodSum hψ C f (h+1) := by
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have he : (2:O) ∣ π^0 ∨ h ≤ 0 := .inl ht.dvd
  refine (periodSum_stable hψ hm hp.not_isUnit (by decide : 0 < 1)
    hf.toSiegel hb he (d := r) (by simpa [cutoff] using hr)).trans ?_
  exact congrArg (periodSum hψ C f ·) (show cutoff h 1 0 = h+1 by simp [cutoff])

include hψ in
theorem gunjiDensity_stable {C : Matrix (Fin n) (Fin n) O} (hb : PolarBound π h C) (hr : h < r) :
    gunjiDensity (residue π r π) (reduceMatrix π r C) a =
      gunjiDensity (residue π (h+1) π) (reduceMatrix π (h+1) C) a := by
  rw [gunjiDensity_generator hp ht hψ hχ a hv,gunjiDensity_generator hp ht hψ hχ a hv]
  exact stable_period hp ht hψ (generator_ramified hp hχ _ _) hb hr

theorem gunjiPartial_stable {C : Matrix (Fin n) (Fin n) O} (hb : PolarBound π h C)
    (hr : h < r) (t : Fin (n+1)) :
    gunjiPartial (hψ.level r) (residue π r π) (reduceMatrix π r C) a t =
      gunjiPartial (hψ.level (h+1)) (residue π (h+1) π) (reduceMatrix π (h+1) C) a t := by
  rw [gunjiPartial_periodSum hp ht hψ hχ a hv,gunjiPartial_periodSum hp ht hψ hχ a hv,
    stable_period hp ht hψ (standardSection_tame hp hχ t).1 hb hr]

variable {p : Params} (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1))
    (hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T)
    (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ h)

include hq hg hpi hα hm

theorem gunjiPartial_partition (e : Equiv.Perm (Fin n)) (he : AlmostMonotone (A ∘ e))
    (t : Fin (n+1)) :
    gunjiPartial (hψ.level (h+1)) (residue π (h+1) π)
      (reduceMatrix π (h+1) (diagonal (diagonalData π A α))) a t =
    rankOneGauss hψ χ (-1)^(n-t.val) * series p (A ∘ e) (signs χ α ∘ e) t.val := by
  rw [gunjiPartial_periodSum hp ht hψ hχ a hv,
    periodSum_partition hp ht hψ hχ hq hg hpi A α hα hm e he]

theorem gunjiDensity_partition (e : Equiv.Perm (Fin n)) (he : AlmostMonotone (A ∘ e)) :
    gunjiDensity (residue π (h+1) π)
      (reduceMatrix π (h+1) (diagonal (diagonalData π A α))) a =
      generating p (A ∘ e) (signs χ α ∘ e) (rankOneGauss hψ χ (-1)) := by
  rw [gunjiDensity_generator hp ht hψ hχ a hv,
    periodSum_reorder hψ hχ (generator_ramified hp hχ _ _) _ e]
  exact partition_generator hp ht hψ hχ hq hg hpi _ he
    (α := α ∘ e) (fun _ => hα _) (fun _ => hm _)

end RamifiedSiegelSeries.Local
