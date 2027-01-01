module

public import RamifiedSiegelSeries.GlobalSharpLowerChart
public import RamifiedSiegelSeries.GlobalSharpBasic
public import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Necessity of the half-plane for any positive metric

Normalize the tuples of the prime family by dividing by p. They belong
to a compact set away from the origin, since one coordinate equals 1.
Every real power of their metric height thus has a positive minimum.
Summation over the (p−1)pⁿ tuples at each prime forces 2a > n+2 in
degree n+1 by divergence of the reciprocal prime sum.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Metric

namespace SharpLower

variable {n : ℕ} {H : Matrix (Choice (n+1)) (Choice (n+1)) ℝ}

private theorem uniform (hH : H.PosDef) (a : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Family n,
      c * (x.1.val : ℝ) ^ (2 * (-a)) ≤ height H (tuple x).val ^ (-a) := by
  let q (v : Choice (n+1) → ℝ) := v ⬝ᵥ H *ᵥ v
  let b := (permCount (n+1) : ℝ)
  have hb : 1 ≤ b := by
    unfold b permCount
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin (n+1))))
  let K := closedBall (0 : Choice (n+1) → ℝ) b ∩ {x | x Sum.inl = 1}
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_eq (continuous_apply _) continuous_const)
  have hn : K.Nonempty := by
    refine ⟨fun _ => 1, ?_, rfl⟩
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (zero_le_one.trans hb)]
    intro i
    simpa using hb
  have hq (v) (hv : v ∈ K) : 0 < q v := by
    have hv0 : v ≠ 0 := by
      intro he
      have h : v Sum.inl = 1 := hv.2
      simp [he] at h
    simpa only [q,star_trivial] using hH.dotProduct_mulVec_pos hv0
  have hcont : Continuous q :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨w,hw,hmin⟩ := hc.exists_isMinOn hn
    (hcont.continuousOn.rpow_const (p := -a) (fun v hv => .inl (hq v hv).ne'))
  refine ⟨q w ^ (-a),Real.rpow_pos_of_pos (hq w hw) _,?_⟩
  intro x
  let p : ℝ := x.1.val
  have hp : 0 < p := by unfold p; exact_mod_cast x.1.property.pos
  let v := realVec (tuple x).val
  let u := p⁻¹ • v
  have hu : u ∈ K := by
    constructor
    · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
        inv_mul_le_iff₀ hp, mul_comm, pi_norm_le_iff_of_nonneg
          (mul_nonneg (zero_le_one.trans hb) hp.le)]
      intro i
      change ‖((tuple x).val i : ℝ)‖ ≤ b * p
      rw [Real.norm_eq_abs]
      unfold b p
      exact_mod_cast tuple_bound x i
    · change p⁻¹ * ((tuple x).val Sum.inl : ℝ) = 1
      rw [show (tuple x).val Sum.inl = (x.1.val : ℤ) from (exists_tuple x.2).choose_spec.1,
        Int.cast_natCast]
      exact inv_mul_cancel₀ hp.ne'
  have he : height H (tuple x).val = q u * p^2 := by
    have hpu : p • u = v := smul_inv_smul₀ hp.ne' v
    change q v = _
    rw [← hpu]
    unfold q
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  have hpow : p ^ (2 * (-a)) = (p^2) ^ (-a) := by
    simpa using Real.rpow_natCast_mul hp.le 2 (-a)
  change q w ^ (-a) * p ^ (2 * (-a)) ≤ _
  rw [he,hpow,Real.mul_rpow (hq u hu).le (sq_nonneg p)]
  exact mul_le_mul_of_nonneg_right (hmin hu) (by positivity)

private theorem force_exponent {r : ℝ}
    (hs : Summable (fun x : Family n => (x.1.val : ℝ) ^ r)) :
    (n:ℝ) + 1 + r < -1 := by
  apply Nat.Primes.summable_rpow.mp
  apply (hs.sigma.mul_left 2).of_nonneg_of_le (fun p => by positivity)
  intro p
  have hp : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
  have hp' : 0 < (p.val : ℝ) := by linarith
  rw [tsum_fintype]
  change _ ≤ 2 * ∑ _ : Parameters n p, (p.val : ℝ)^r
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_sub p.property.one_lt.le, Nat.cast_one,
    Real.rpow_add hp', Real.rpow_add hp', Real.rpow_natCast, Real.rpow_one]
  have he : (p.val : ℝ) ≤ 2 * ((p.val : ℝ) - 1) := by linarith
  calc
    _ = p.val * ((p.val : ℝ)^n * (p.val : ℝ)^r) := by ring
    _ ≤ 2 * ((p.val : ℝ) - 1) * ((p.val : ℝ)^n * (p.val : ℝ)^r) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

theorem necessary_succ (hH : H.PosDef) {a : ℝ}
    (hs : Summable (fun v : oriented (n+1) => height H v.val ^ (-a))) :
    ((↑(n+1 : ℕ) : ℝ) + 1)/2 < a := by
  obtain ⟨c,hc,hb⟩ := uniform hH a
  have ht : Summable (fun x : Family n => (x.1.val : ℝ) ^ (2 * (-a))) := by
    apply ((hs.comp_injective tuple_injective).mul_left c⁻¹).of_nonneg_of_le
      (fun x => by positivity)
    intro x
    rw [le_inv_mul_iff₀ hc]
    exact hb x
  have he := force_exponent ht
  push_cast
  linarith

end SharpLower

/-- Necessity, including the boundary, for the full oriented Plücker sum. -/
theorem sharp_necessary {n : ℕ} (hn : 0 < n) {H : Matrix (Choice n) (Choice n) ℝ}
    (hH : H.PosDef) {a : ℝ}
    (hs : Summable (fun v : oriented n => height H v.val ^ (-a))) :
    ((n : ℝ) + 1)/2 < a := by
  cases n with
  | zero => omega
  | succ n => exact SharpLower.necessary_succ hH hs

end RamifiedSiegelSeries.Spherical
