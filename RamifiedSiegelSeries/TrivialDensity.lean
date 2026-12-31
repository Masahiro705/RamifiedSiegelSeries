module

public import RamifiedSiegelSeries.TrivialImage

/-!
# Rank pieces of the ordinary Siegel polynomial

At any level above a polar bound and for every complex exponent, a
single standard section selects precisely one rank in the finite
Fourier formula. Their sum recovers the usual Siegel polynomial and
its integral specializations count hyperbolic representations.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset MeasureTheory Polynomial
open scoped Classical

variable {n r h : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} [∀ k, Fintype (Level π k)]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)

include hp ht hψ

theorem sectionWeight_image (S : Sym n (Level π r)) (σ : ℂ) (t : Fin (n+1)) :
    sectionWeight π (sectionAt π (1 : F → ℂ) (center n σ) t) r S =
      if GunjiRank S (n-t.val) then
        ((Nat.card (Level π 1) : ℂ)^(-σ))^Nat.log (Nat.card (Level π 1)) (imageSize S.val)
      else 0 := by
  obtain ⟨ω,hω,hsq,hπ⟩ := exists_tameQuadratic F hp ht
  obtain ⟨j,k,u,_,_,H⟩ := openCell_denominator (F := F) hp ht r (symRep π r S)
  have hi := denominator_image hp ht hψ S j k u H
  have hq := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have he : GunjiRank S (n-t.val) ↔ j=t := by
    rw [GunjiRank.support_iff hp ht hω S t,sectionWeight,H _ _ hω (standardSection_tame hp hω t).1,
      weylValue,(standardSection_tame hp hω t).weyl_apply hp j]
    split
    · next hj => simp [hj,hπ,hω.nonzero (u.isUnit.map (algebraMap O F)).ne_zero]
    · next hj => simp [hj]
  have hn : algebraMap O F π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  have hm := inverseNorm_spec F hp
  let s := center n σ
  simp only [he]
  rw [hi,Nat.log_pow hq,
    sectionWeight,standard_factor hp hω hsq]
  dsimp only
  rw [H _ _ hω (standardSection_tame hp hω t).1,
    H _ _ (hω.inducing_tame hp hm n s) (sectionAt_standard hp hω s t).1,
    weylValue,weylValue,(standardSection_tame hp hω t).weyl_apply hp j,
    (sectionAt_standard hp hω s t).weyl_apply hp j,hπ,
    show inducing ω (inverseNorm π F) n s (algebraMap O F π) =
      (Nat.card (Level π 1) : ℂ)^σ by
        rw [show inducing ω (inverseNorm π F) n s = centered π ω n (center n σ) from rfl,
          centered_shift _ _ _ hn,hm.2.2,hπ,one_mul,Complex.ofReal_natCast],
    inducing_unit hm n s u.isUnit,inv_one,one_pow,Complex.cpow_neg]
  split
  · rw [mul_one,mul_one,mul_one,← mul_assoc,← sq,hω.2.2.1 _ u.isUnit,one_mul]
  simp

variable [MeasurableSpace F] [MeasurableAdd F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    {T : Matrix (Fin n) (Fin n) O} (hb : PolarBound π h T) (hr : h < r)

include hl hv hb hr

theorem uncentered_rank_sum (σ : ℂ) (t : Fin (n+1)) :
    uncenteredSeries π μ ψ T 1 σ t =
      ∑ S : Sym n (Level π r) with GunjiRank S (n-t.val),
        ((Nat.card (Level π 1) : ℂ)^(-σ))^Nat.log (Nat.card (Level π 1)) (imageSize S.val) *
          hψ.level r (-pair (reduceMatrix π r T) S.val) := by
  have hf := (standard F hp (center n σ) t).1.toSiegel
  have he : (2:O) ∣ π^0 ∨ h ≤ 0 := .inl ht.dvd
  rw [uncenteredSeries,siegelSeries,← eventually_stableSeries hl hv hp hψ (by decide : 0 < 1)
    hf.cellLaws hb he r (by simpa [cutoff] using hr),truncatedSeries_eq hl hv hψ T hf.mul_unipotent,
    periodSum,weightedSum,sum_filter]
  exact sum_congr rfl fun S _ => by rw [sectionWeight_image hp ht hψ,ite_mul,zero_mul]

theorem sum_uncentered (σ : ℂ) :
    ∑ t, uncenteredSeries π μ ψ T 1 σ t =
      (siegelPolynomial (Nat.card (Level π 1)) (hψ.level r) (reduceMatrix π r T)).eval
        ((Nat.card (Level π 1) : ℂ)^(-σ)) := by
  simp_rw [uncentered_rank_sum hp ht hψ hl hv hb hr, sum_filter]
  rw [sum_comm,siegelPolynomial_eval,weightedSum]
  refine sum_congr rfl fun S _ => ?_
  obtain ⟨j,_,_,_,hj,_⟩ := section_monomial F hp ht S
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · rw [ite_eq_left ((hj _).mpr rfl)]
  intro t _ htj
  exact ite_eq_right (by rw [hj];omega)

theorem density_eq_sum (a : ℕ) :
    density (reduceMatrix π r T) a = ∑ t, uncenteredSeries π μ ψ T 1 (a:ℂ) t := by
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  rw [sum_uncentered hp ht hψ hl hv hb hr,Complex.cpow_neg,Complex.cpow_natCast,← inv_pow,← one_div]
  exact (interpolate (level_primitive hp hψ r) (residue_card_gt_one hm)
    (fun S => imageSize_power hm S.val) _ _).symm

end RamifiedSiegelSeries.Local.Trivial
