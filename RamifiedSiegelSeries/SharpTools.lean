module

public import RamifiedSiegelSeries.Difference

/-!
# Ingredients for the sharp degree bound

The difference coefficient is itself a polynomial divisible by X.
Integral congruence allows any one of the diagonal entries to be
placed in the varying position of the difference formula.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial Matrix Finset
open scoped Classical

variable {n h : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ}

theorem levelDifference_polynomial (hp : Irreducible π) (hψ : ConductorZero π ψ)
    (ω : O → ℂ) (b : Fin n → O) (d d' : O) (r : ℕ) [Fintype (Level π r)] :
    ∃ P : ℂ[X], P.natDegree ≤ r ∧ X ∣ P ∧
      ∀ χ : F → ℂ, TameQuadratic π χ →
        (∀ a : O, IsUnit a → χ (algebraMap O F a) = ω a) →
        levelDifference hψ χ b d d' r = P.eval (χ (algebraMap O F π))⁻¹ := by
  let ρ := residue π r
  let w (x : Level π r) := (hψ.level r (-(ρ d' * x)) - hψ.level r (-(ρ d * x))) *
    shearFactor (hψ.level r) (ρ ∘ b) x
  have term (x : Level π r) : ∃ P : ℂ[X], P.natDegree ≤ r ∧ X ∣ P ∧
      ∀ χ : F → ℂ, TameQuadratic π χ →
        (∀ a : O, IsUnit a → χ (algebraMap O F a) = ω a) →
        w x * pivotValue π χ r x = P.eval (χ (algebraMap O F π))⁻¹ := by
    by_cases hx : x = 0
    · exact ⟨0,by simp,dvd_zero _,fun _ _ _ => by simp [w,hx]⟩
    let a := Quotient.out x
    let y := (algebraMap O F π ^ r)⁻¹ * algebraMap O F a
    have he : algebraMap O F a = algebraMap O F π ^ r * y :=
      (mul_inv_cancel_left₀ (pow_ne_zero r hψ.map_ne) _).symm
    have hy : y ∉ Set.range (algebraMap O F) := by
      rintro ⟨z,hz⟩
      apply hx
      rw [← show residue π r a = x from Quotient.out_eq x,residue_zero_iff]
      exact ⟨z, IsFractionRing.injective O F (by rw [map_mul,map_pow,hz,he])⟩
    obtain ⟨k,hk,hk',u,hu⟩ := pivot_denominator hp hy (show Elim.bounded π r y from ⟨a,he⟩)
    refine ⟨C (w x * ω u) * X^k, (natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow_le _).trans hk'),dvd_mul_of_dvd_right (dvd_pow_self X (by omega)) _,?_⟩
    intro χ hχ hω
    change w x * χ y = _
    rw [eval_mul,eval_C,eval_pow,eval_X,← hω u u.isUnit,← hu,hχ.1 y _,hχ.map_pow,
      inv_pow,mul_assoc (w x),mul_assoc (χ y),mul_inv_cancel₀ (pow_ne_zero _ (hχ.nonzero hψ.map_ne)),mul_one]
  choose p hd hdiv he using term
  refine ⟨∑ x, p x,natDegree_sum_le_of_forall_le _ _ (fun x _ => hd x),
    dvd_sum (fun x _ => hdiv x), ?_⟩
  intro χ hχ hω
  rw [levelDifference,differenceFactor,eval_finsetSum]
  exact sum_congr rfl fun x _ => he x χ hχ hω

omit [IsDiscreteValuationRing O] in
theorem periodSum_reorder (hψ : ConductorZero π ψ)
    {χ : F → ℂ} (hχ : TameQuadratic π χ)
    {f : Block n F → ℂ} (hf : RamifiedSection π 1 χ f)
    (a : Fin n → O) (e : Equiv.Perm (Fin n))
    (r : ℕ) [Fintype (Level π r)] [DecidableEq (Level π r)] :
    periodSum hψ (diagonal a) f r = periodSum hψ (diagonal (a ∘ e)) f r := by
  let g := e.permMatrix O
  have hg : IsUnit g := by
    exact ⟨⟨g,(e⁻¹).permMatrix O,by rw [show g = e.permMatrix O from rfl, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one],by rw [show g = e.permMatrix O from rfl, ← permMatrix_mul,
      mul_inv_cancel, permMatrix_one]⟩,rfl⟩
  let G := reduceMatrix π r g
  have hG : IsUnit G := hg.map (residue π r).mapMatrix
  have hw (S : Sym n (Level π r)) : sectionWeight π f r (congruence G S) = sectionWeight π f r S := by
    obtain ⟨T,rfl⟩ : ∃ T : Sym n O, reduceSym π r T = S := ⟨_, reduceSym_symRep _ _ _⟩
    unfold G
    rw [← reduceSym_congruence,hf.toSiegel.sectionWeight_reduce hψ.ne,
      hf.toSiegel.sectionWeight_reduce hψ.ne,fractionSym_congruence,hf.integral_congruence hχ g hg]
  have hge (i j : Fin n) : G i j = if e i = j then 1 else 0 := by
    simp [G,g,reduceMatrix_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,apply_ite,eq_comm]
    split <;> simp_all
  unfold periodSum weightedSum
  refine Fintype.sum_bijective (congruence G)
    (Finite.injective_iff_bijective.mp (congruence_injective hG)) _ _ fun S => ?_
  rw [hw,reduceMatrix,reduceMatrix,diagonal_map (map_zero _),diagonal_map (map_zero _),
    pair_diag,pair_diag]
  congr 3
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp [congruence, Matrix.mul_apply, hge,ite_mul,mul_ite]

/-- Lower a sum to any common level above the largest exponent. -/
theorem periodSum_diag_lower [∀ k, Fintype (Level π k)] [∀ k, DecidableEq (Level π k)]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    {χ : F → ℂ} {f : Block n F → ℂ} (hf : RamifiedSection π 1 χ f)
    {a : Fin n → O} (ha : ∀ i, a i ∣ π^h) {r : ℕ} (hr : h ≤ r) :
    periodSum hψ (diagonal a) f (r+1) = periodSum hψ (diagonal a) f (h+1) := by
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  have he : (2:O) ∣ π^0 ∨ h ≤ 0 := .inl ht.dvd
  refine (periodSum_stable hψ hm hp.not_isUnit (by decide : 0 < 1) hf.toSiegel
      (PolarBound.diag_of_dvd ht ha) he (d := r+1) (by simpa [cutoff] using hr)).trans ?_
  exact congrArg (fun k => periodSum hψ (diagonal a) f k) (show cutoff h 1 0 = h+1 by simp [cutoff])

end RamifiedSiegelSeries.Local
