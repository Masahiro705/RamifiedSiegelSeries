module

public import RamifiedSiegelSeries.IntertwinerComparison

/-!
# The small polynomial presentation in the spectral variable

The auxiliary denominator from the finite-state construction disappears.
The entry relations at its zeros follow by continuity of the integrals.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Polynomial MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {q : ℝ} {β : ℂ}

def coreMatrix (q : ℝ) (β : ℂ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X] :=
  Matrix.of (reversedCore q β n)

def coreDen (q : ℝ) (β : ℂ) (n : ℕ) : ℂ[X] := reversedCore q β n 0 (Fin.last n)

theorem coreMatrix_degree (q : ℝ) (β : ℂ) (n : ℕ) (i j : Fin (n+1)) :
    (coreMatrix q β n i j).natDegree ≤ n/2 * 2 := by
  apply le_trans natDegree_comp_le
  rw [natDegree_X_pow]
  exact Nat.mul_le_mul_right 2 (natDegree_reflect_le.trans (max_le le_rfl
    (continuedMatrixPoly_degree q β n i j)))

theorem exists_beta (x : ℂ) : ∃ β : ℂ, β^2 = x := by
  refine ⟨x^((1:ℂ)/2),?_⟩
  rw [← Complex.cpow_mul_nat, Nat.cast_ofNat, one_div,inv_mul_cancel₀ (by norm_num),Complex.cpow_one]

theorem coreDen_ne (hq : 1 < q) (β : ℂ) (n : ℕ) : coreDen q β n ≠ 0 := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, (X * badParameters q n).eval z ≠ 0 := by
    by_contra! h
    exact mul_ne_zero X_ne_zero (badParameters_ne hq n)
      (Polynomial.funext fun z => by rw [eval_zero, h z])
  rw [eval_mul,eval_X] at hz
  have hn := left_ne_zero_of_mul hz
  have hr := regular_of_eval hn (right_ne_zero_of_mul hz)
  exact fun he => (reversedCore_normalize hq hn hr β).1 (by
    change (coreDen q β n).eval z = 0
    rw [he,eval_zero])

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    [MeasurableMul₂ F] {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {s : ℂ}

theorem core_identity_of_continuousAt
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β ^ 2 = ω (-1) / (Nat.card (Level π 1) : ℂ))
    (hs : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) (i j : Fin (n+1))
    (hc : ContinuousAt (fun t => intertwiningMatrix π μ ω t i j) s) :
    (coreDen (Nat.card (Level π 1) : ℝ) β n).eval (spectralVar π s) *
      intertwiningMatrix π μ ω s i j =
        (coreMatrix (Nat.card (Level π 1) : ℝ) β n i j).eval (spectralVar π s) := by
  let m := Nat.card (Level π 1)
  have hm : 1 < m := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hn : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let E := coreMatrix (m:ℝ) β n i j
  let d := coreDen (m:ℝ) β n
  obtain ⟨D,P,hD,H⟩ := intertwiningMatrix_rational hl hv hp ht hω hsq
  have htst : P i j * d = D * E :=
    intertwiningMatrix_entryTest hl hv hp ht hω hsq hβ D P H i j
  have h₁ := ((analyticAt_eval_neg_cpow d hn s).continuousAt.mul hc).tendsto
  have h₂ := (analyticAt_eval_neg_cpow E hn s).continuousAt.tendsto
  have he : ∀ᶠ t : ℂ in 𝓝 s, (n : ℝ)*(n+1)/2 < t.re + ((n : ℝ)+1)/2 :=
    (Complex.continuous_re.continuousAt.add_const (((n : ℝ)+1)/2)).eventually
      (lt_mem_nhds hs)
  apply tendsto_nhds_unique_of_eventuallyEq (h₁.mono_left nhdsWithin_le_nhds)
    (h₂.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ)))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,polynomial_ne_zero_punctured hm hD s] with t hr hd
  apply mul_left_cancel₀ hd
  change D.eval ((m:ℂ)^(-t)) * (d.eval ((m:ℂ)^(-t)) * intertwiningMatrix π μ ω t i j) =
    D.eval ((m:ℂ)^(-t)) * E.eval ((m:ℂ)^(-t))
  rw [mul_comm (d.eval _), ← mul_assoc, H t hr, ← eval_mul, htst, eval_mul]

end RamifiedSiegelSeries.Local
