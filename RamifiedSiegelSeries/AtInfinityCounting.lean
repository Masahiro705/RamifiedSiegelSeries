module

public import RamifiedSiegelSeries.AtInfinityNorm
public import RamifiedSiegelSeries.FiniteFourierComparison

/-!
# The rank transform on the finite zero-Gram set

Extend a rank function by zero to the space of all tuples. Its ordinary
counting norm is the weighted rank norm, and its compressed Fourier
transform is the lift of the finite matrix C.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open AtInfinity Matrix Finset Module
open scoped Classical ComplexConjugate

variable {n m : ℕ} {q : ℝ}

private theorem frame_real (q : ℝ) (m i j : ℕ) (f : ℕ → ℕ → ℂ)
    (hf : ∀ k t, conj (f k t) = f k t) :
    conj (frameSum q m i j f) = frameSum q m i j f := by
  induction j generalizing f with
  | zero => exact hf _ _
  | succ j ih =>
    rw [frameSum]
    apply ih
    intro k t
    simp [step,hf]

theorem C_real (q : ℝ) (m n : ℕ) (i j : Fin (min m n+1)) :
    conj (C q m n i j) = C q m n i j := by
  have hs (k : ℕ) :
      conj (frameSum q m i j (fun b _ => if b = k then 1 else 0)) =
      frameSum q m i j (fun b _ => if b = k then 1 else 0) :=
    frame_real q _ _ _ _ (by intros; split <;> simp)
  simp [C,entry,value,mobius,pairSum,hs]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype V] [Fintype K] {B : V →ₗ[K] V →ₗ[K] K}

def rankWeight (B : V →ₗ[K] V →ₗ[K] K) (m n : ℕ) (i : Fin (min m n+1)) : ℝ :=
  (stratum B n i.val).card

theorem rankWeight_pos (h : SplitOdd B m) (n : ℕ) (i : Fin (min m n+1)) :
    0 < rankWeight B m n i := by
  have hq := Fintype.one_lt_card (α := K)
  have hn (k : ℕ) (hk : 0 < k) : (Fintype.card K:ℂ)^k - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (one_lt_pow₀ hq hk.ne').ne'
  have hs : ((stratum B n i.val).card : ℂ) ≠ 0 := by
    rw [null_stratum_card h (show i.val ≤ m by omega)]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun a ha => ?_)
      (prod_ne_zero_iff.mpr fun a ha => ?_)
    · have := mem_range.mp ha
      exact div_ne_zero (hn _ (by omega)) (hn _ (by omega))
    · apply sub_ne_zero.mpr
      exact_mod_cast (pow_lt_pow_right₀ hq (show a < n by have := mem_range.mp ha; omega)).ne'
  unfold rankWeight
  exact_mod_cast Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hs)

theorem rank_self_adjoint (h : SplitOdd B m) (n : ℕ) (i j : Fin (min m n+1)) :
    (rankWeight B m n i : ℂ) * C (Fintype.card K) m n i j =
      (rankWeight B m n j : ℂ) * conj (C (Fintype.card K) m n j i) := by
  rw [C_real]
  simp only [C,Matrix.of_apply,rankWeight,Complex.ofReal_natCast]
  exact rank_balance h _ _ _ _

/-- A function supported on the null cone and constant on rank strata. -/
def rankLift (B : V →ₗ[K] V →ₗ[K] K) (m n : ℕ) (v : CVec (min m n)) (Z : Fin n → V) : ℂ :=
  ∑ i : Fin (min m n+1), if Z ∈ stratum B n i.val then v i else 0

omit [Fintype K] in
theorem rankLift_eq {Z : Fin n → V} (v : CVec (min m n))
    {i : Fin (min m n+1)} (hZ : Z ∈ stratum B n i.val) : rankLift B m n v Z = v i := by
  rw [rankLift,sum_eq_single_of_mem i (mem_univ i),ite_eq_left hZ]
  exact fun _ _ h => ite_eq_right fun hv =>
    h (Fin.ext ((mem_stratum.mp hv).1.symm.trans (mem_stratum.mp hZ).1))

omit [Fintype K] in
theorem rankLift_normSq (B : V →ₗ[K] V →ₗ[K] K) (m n : ℕ) (v : CVec (min m n)) :
    ∑ Z, ‖rankLift B m n v Z‖^2 = normSq (rankWeight B m n) v := by
  trans ∑ Z, ∑ i : Fin (min m n+1), if Z ∈ stratum B n i.val then ‖v i‖^2 else 0
  · refine sum_congr rfl fun Z _ => ?_
    by_cases h : ∃ i : Fin (min m n+1), Z ∈ stratum B n i.val
    · obtain ⟨i,hi⟩ := h
      rw [rankLift_eq v hi,sum_eq_single_of_mem i (mem_univ i),ite_eq_left hi]
      exact fun _ _ h => ite_eq_right fun hv =>
        h (Fin.ext ((mem_stratum.mp hv).1.symm.trans (mem_stratum.mp hi).1))
    push Not at h
    simp [rankLift,h]
  rw [sum_comm]
  simp [normSq,rankWeight]

/-- Normalized finite Fourier transform followed by restriction to the null cone. -/
def restrictedFourier (B : V →ₗ[K] V →ₗ[K] K) (ψ : AddChar K ℂ)
    (m n : ℕ) (f : (Fin n → V) → ℂ) (u : Fin n → V) : ℂ :=
  if ∀ i j, B (u i) (u j) = 0 then
    (((Real.sqrt (Fintype.card K) : ℂ)⁻¹ ^ (2*m+1)) ^ n) *
      ∑ Z : Fin n → V, f Z * ψ (-∑ l, B (u l) (Z l))
  else 0

theorem restrictedFourier_rankLift (h : SplitOdd B m) {ψ : AddChar K ℂ} (hψ : ψ ≠ 0)
    (n : ℕ) (v : CVec (min m n)) :
    restrictedFourier B ψ m n (rankLift B m n v) =
      rankLift B m n (C (Fintype.card K) m n *ᵥ v) := by
  funext u
  rw [restrictedFourier]
  split
  · rename_i hu
    have hi := (isotropic_columns_iff u).mpr hu
    let i : Fin (min m n + 1) := ⟨finrank K (columns K u),
      Nat.lt_succ_of_le (le_min (isotropic_bound h hi) (columns_bound u))⟩
    have he : u ∈ stratum B n i.val := mem_stratum.mpr ⟨rfl,hi⟩
    rw [rankLift_eq _ he]
    simp only [rankLift,sum_mul,ite_mul,zero_mul]
    rw [sum_comm,mul_sum,Matrix.mulVec,dotProduct]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_ite_mem,univ_inter,← mul_sum,mul_left_comm,← C_apply h hψ i j u he]
    rw [mul_comm]
  · rename_i hu
    symm
    exact sum_eq_zero fun _ _ => ite_eq_right fun he =>
      hu ((isotropic_columns_iff u).mp (mem_stratum.mp he).2)

local notation "q₀" => (Fintype.card K : ℝ)

/-- The rank matrix has all the listed eigenvalues with their multiplicities. -/
theorem C_spectrum (h : SplitOdd B m) (n : ℕ) :
    (C q₀ m n).charpoly =
      ∏ j : Fin (min m n+1), (Polynomial.X - Polynomial.C (theta q₀ n j)) :=
  charpoly_of_row_identity (by exact_mod_cast (Fintype.one_lt_card (α := K))) (C_mul_W h n)

/-- Corollary 14.3, in terms of the maximum norm ratio of actual functions
on the finite space. Zeros off the null cone do not change either sum.
The assertion includes attainment, even in the endpoint dimensions. -/
theorem rank_operator_norm (h : SplitOdd B m) {ψ : AddChar K ℂ} (hψ : ψ ≠ 0) (n : ℕ) :
    IsGreatest {r : ℝ | ∃ v : CVec (min m n),
      0 < ∑ Z, ‖rankLift B m n v Z‖^2 ∧
      r = Real.sqrt ((∑ Z, ‖restrictedFourier B ψ m n (rankLift B m n v) Z‖^2) /
        (∑ Z, ‖rankLift B m n v Z‖^2))}
      ((Real.sqrt q₀)⁻¹ ^ n) := by
  have hq : 1 < q₀ := by exact_mod_cast (Fintype.one_lt_card (α := K))
  obtain ⟨hb,v,hv,he⟩ := sharp_counting_bound hq (C_mul_W h n)
    (rankWeight B m n) (rankWeight_pos h n) (rank_self_adjoint h n)
  have hz : 0 ≤ (Real.sqrt q₀)⁻¹ ^ n := by positivity
  simp_rw [restrictedFourier_rankLift h hψ,rankLift_normSq]
  constructor
  · refine ⟨v,hv,?_⟩
    rw [he,mul_div_cancel_right₀ _ hv.ne',Real.sqrt_sq hz]
  · rintro _ ⟨u,hu,rfl⟩
    exact (Real.sqrt_le_iff.mpr ⟨hz,(div_le_iff₀ hu).mpr (hb u)⟩)

end RamifiedSiegelSeries.FiniteFourier
