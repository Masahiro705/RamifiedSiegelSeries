module

public import RamifiedSiegelSeries.TrivialDifferences

/-!
# A generating function in the number of nonintegral pivots

All ranks use the same additive character and the same uncentered exponent.
The finite formulations allow induction in rank without choosing compatible
systems of measures.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset MeasureTheory
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {ω : F → ℂ} [∀ i, Fintype (Level π i)]
    {m n r : ℕ}

def χAt (π : O) [Finite (Level π 1)] (ω : F → ℂ) (σ : ℂ) :=
  centered π ω 0 (center 0 σ)

theorem χAt_eq (π : O) [Finite (Level π 1)] (ω : F → ℂ) (n : ℕ) (σ : ℂ) :
    χAt π ω σ = centered π ω n (center n σ) := by
  funext x
  simp [χAt,centered,inducing,center]

def coeff (hψ : ConductorZero π ψ) (b : Fin n → O) (d : ℕ) (σ Y : ℂ) :=
  periodSum hψ (diagonal b) (generator π (χAt π 1 σ) Y n) (d+1)

theorem coeff_sum (hψ : ConductorZero π ψ) (b : Fin n → O) (d : ℕ) (σ Y : ℂ) :
    coeff hψ b d σ Y = ∑ t : Fin (n+1), Y^(n-t.val) *
      periodSum hψ (diagonal b) (sectionAt π 1 (center n σ) t) (d+1) := by
  simp only [coeff,χAt_eq π (1 : F → ℂ) n,periodSum,weightedSum,sectionWeight,
    generator,sectionAt,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)

include hp ht

theorem coeff_lower {b : Fin n → O} {d : ℕ} (hb : ∀ i, b i ∣ π^d)
    (hd : d ≤ r) (σ Y : ℂ) :
    coeff hψ b r σ Y = coeff hψ b d σ Y := by
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have he : (2:O) ∣ π^0 ∨ d ≤ 0 := .inl ht.dvd
  rw [coeff_sum,coeff_sum]
  refine sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  refine (periodSum_stable hψ hm hp.not_isUnit (by decide : 0 < 1)
    (standard F hp _ _).1.toSiegel (PolarBound.diag_of_dvd ht hb) he
    (d := r+1) (by simpa [cutoff] using hd)).trans ?_
  exact congrArg (fun k => periodSum hψ _ _ k) (show cutoff d 1 0 = d+1 by simp [cutoff])

theorem coeff_integral [MeasurableSpace F] [MeasurableAdd F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    {b : Fin n → O} (hb : ∀ i, b i ∣ π^r) (σ Y : ℂ) :
    coeff hψ b r σ Y = ∑ t : Fin (n+1), Y^(n-t.val) *
      uncenteredSeries π μ ψ (diagonal b) 1 σ t := by
  simp only [coeff_sum,uncenteredSeries,period_value hl hv hp ht hψ (PolarBound.diag_of_dvd ht hb)]

include hω hsq

theorem generator_factor (σ Y : ℂ) (S : Sym n (Level π r)) :
    sectionWeight π (generator π (χAt π (1 : F → ℂ) σ) Y n) r S =
      sectionWeight π (generator π ω 1 n) r S *
        sectionWeight π (generator π (χAt π ω σ) Y n) r S := by
  have hc := hω.inducing_tame hp (inverseNorm_spec F hp) 0 (center 0 σ)
  obtain ⟨i,w,_,hw,hg,hi⟩ := GunjiRank.weights hp ht hω S
  obtain ⟨j,v,_,hv,hg',hj⟩ := GunjiRank.weights hp ht hc S
  have hij : i = j := by
    have he := (hj _).mp ((hi _).mpr rfl)
    omega
  subst j
  change ∀ t, sectionWeight π (standardSection π (χAt π ω σ) t) r S = _ at hv
  change ∀ y, sectionWeight π (generator π (χAt π ω σ) y n) r S = _ at hg'
  rw [hg,hg',one_pow,one_mul,χAt_eq π (1 : F → ℂ) n]
  change (∑ t : Fin (n+1), Y^(n-t.val) *
    sectionWeight π (sectionAt π (1 : F → ℂ) (center n σ) t) r S) = _
  have h (t : Fin (n+1)) : sectionWeight π (sectionAt π (1 : F → ℂ) (center n σ) t) r S =
      (if i = t then w else 0) * (if i = t then v else 0) := by
    rw [← hw,← hv,χAt_eq π ω n,standard_factor hp hω hsq]
    rfl
  simp only [h]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp; ring
  intro j _ hj
  simp [Ne.symm hj]

theorem gen_shear (σ Y : ℂ) (u : Fin m → Level π r) (S : Sym (m+1) (Level π r)) :
    sectionWeight π (generator π (χAt π (1 : F → ℂ) σ) Y (m+1)) r
        (congruence (Elim.shear (Fin.cons 0 u) 0) S) =
      sectionWeight π (generator π (χAt π (1 : F → ℂ) σ) Y (m+1)) r S := by
  have hc := hω.inducing_tame hp (inverseNorm_spec F hp) 0 (center 0 σ)
  rw [generator_factor hp ht hω hsq,generator_factor hp ht hω hsq]
  exact congrArg₂ (· * ·)
    ((generator_ramified hp hω 1 _).border_shear hp hω _ _ _)
    ((generator_ramified hp hc Y _).border_shear hp hc _ _ _)

theorem gen_weight (σ Y : ℂ) (x : Level π r) (S : Sym m (Level π r)) :
    sectionWeight π (generator π (χAt π (1 : F → ℂ) σ) Y (m+1)) r (border x 0 S) =
      (if x = 0 then 1 else pivotValue π (χAt π (1 : F → ℂ) σ) r x * Y) *
        sectionWeight π (generator π (χAt π (1 : F → ℂ) σ) Y m) r S := by
  have hc : TameQuadratic π (χAt π ω σ) :=
    hω.inducing_tame hp (inverseNorm_spec F hp) 0 (center 0 σ)
  rw [generator_factor hp ht hω hsq,generator_factor hp ht hω hsq,
    generator_weight hp ht hω,generator_weight hp ht hc]
  split
  · simp
  unfold χAt
  rw [pivot_factor hsq]
  ring

theorem coeff_perm (b : Fin n → O) (e : Equiv.Perm (Fin n)) (r : ℕ) (σ Y : ℂ) :
    coeff hψ b r σ Y = coeff hψ (b ∘ e) r σ Y := by
  let g := e.permMatrix O
  have hg : IsUnit g := by
    exact ⟨⟨g,(e⁻¹).permMatrix O,by rw [show g = e.permMatrix O from rfl, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one],by rw [show g = e.permMatrix O from rfl, ← permMatrix_mul,
      mul_inv_cancel, permMatrix_one]⟩,rfl⟩
  let G := reduceMatrix π (r+1) g
  have hG : IsUnit G := hg.map (residue π (r+1)).mapMatrix
  have hc : TameQuadratic π (χAt π ω σ) :=
    hω.inducing_tame hp (inverseNorm_spec F hp) 0 (center 0 σ)
  have hge (i j : Fin n) : G i j = if e i = j then 1 else 0 := by
    simp [G,g,reduceMatrix_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,apply_ite,eq_comm]
    split <;> simp_all
  unfold coeff periodSum weightedSum
  refine Fintype.sum_bijective (congruence G)
    (Finite.injective_iff_bijective.mp (congruence_injective hG)) _ _ fun S => ?_
  rw [generator_factor hp ht hω hsq,generator_factor hp ht hω hsq,
    GunjiRank.generator_congr hp hω _ _ _ hG,GunjiRank.generator_congr hp hc _ _ _ hG,
    reduceMatrix,reduceMatrix,diagonal_map (map_zero _),diagonal_map (map_zero _),
    pair_diag,pair_diag]
  congr 3
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp [congruence, Matrix.mul_apply, hge,ite_mul,mul_ite]


theorem coeff_step {e : ℕ} {A : Fin m → ℕ} {α : Fin m → O} {a : O} {z : ℂ}
    (hπ : ω (algebraMap O F π) = 1) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e+1) (σ Y : ℂ) :
    let b := diagonalData π A α
    coeff hψ (Fin.cons (π^(e+1)*a) b) (e+1) σ Y -
      coeff hψ (Fin.cons (π^e*a) b) (e+1) σ Y =
      oneStepCoeff (seriesParams hψ ω z σ) A (signs ω α) (ω (algebraMap O F (-a))) e *
        Y * coeff hψ b (e+1) σ Y := by
  intro b
  have hb (i : Fin m) : b i ∣ π^(e+1) :=
    (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hA i)) _)
  have hd : π^e ∣ π^(e+1)*a - π^e*a :=
    dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _) (dvd_mul_right _ _)
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  let ρ := residue π (e+2)
  have he (d : O) : reduceMatrix π (e+2) (diagonal (Fin.cons d b)) =
      diagonal (Fin.cons (ρ d) (ρ ∘ b)) := by
    rw [reduceMatrix, diagonal_map (map_zero _)]
    congr 1
    funext i
    cases i using Fin.cases <;> simp [ρ]
  have he' : reduceMatrix π (e+2) (diagonal b) = diagonal (ρ ∘ b) := diagonal_map (map_zero ρ)
  let p := pivotValue π (χAt π (1 : F → ℂ) σ) (e+2)
  have hval :
      differenceFactor (hψ.level (e+2)) (ρ ∘ b) (ρ (π^e*a)) (ρ (π^(e+1)*a)) (fun x => p x * Y) =
        oneStepCoeff (seriesParams hψ ω z σ) A (signs ω α) (ω (algebraMap O F (-a))) e * Y := by
    rw [← differenceCoeff_one_step hp ht hψ hω hz hα ha hsq hπ hA]
    unfold p
    rw [χAt_eq π (1 : F → ℂ) m]
    unfold differenceCoeff
    dsimp only
    rw [Subsingleton.elim (@Fintype.ofFinite _ (level_finite hp.ne_zero (e+2)))
      (inferInstance : Fintype (Level π (e+2))),levelDifference]
    rw [differenceFactor,differenceFactor,sum_mul]
    exact sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  rw [coeff,coeff,coeff,periodSum,periodSum,periodSum,he,he,he',← hval]
  refine weightedSum_difference (hψ.primitive hm (e+1)) (by simpa only [map_ofNat] using ht.map ρ)
    _ _ _ _ (level_separation hp hd hb) (gen_shear hp ht hω hsq _ _) ?_
  intro x hx S
  rw [gen_weight hp ht hω hsq,ite_eq_right hx]

end RamifiedSiegelSeries.Local.Trivial
