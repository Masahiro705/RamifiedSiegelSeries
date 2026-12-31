module

public import RamifiedSiegelSeries.Continued
public import RamifiedSiegelSeries.RawMatrix
public import RamifiedSiegelSeries.FiniteSum

/-!
# Row functional equations and scalar equations

Let W and W' be arbitrary linear functionals. The row equation
`W' ∘ M(u) = γ • W` is equivalent to one scalar equation for every
q-Krawtchouk column. This equivalence does not divide by an eigenvalue.
Composing the two row equations gives a necessary normalization identity
for γ and γ'. Conversely, one row equation with γ nonzero and the
normalization identity imply the other row equation.

The finite-sum specialization expresses each side as a single weighted
Siegel sum. Establishing either equation for a particular local integral
requires a separate identification of its functionals and normalization.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Matrix Finset

variable {q : ℝ} {β u γ γ' : ℂ} {n : ℕ} {W W' : CRow n}

private theorem basis_criterion (hq : 1 < q) (hβ : β ≠ 0) (A : Square n) (f : ℕ → ℂ)
    (ha : ∀ j, j ≤ n → A *ᵥ cFullCol q β n j = f j • cFullCol q β n j)
    (W W' : CRow n) (γ : ℂ) :
    W' ∘ₗ A.mulVecLin = γ • W ↔
      ∀ j, j ≤ n → f j * W' (cFullCol q β n j) = γ * W (cFullCol q β n j) := by
  constructor
  · intro h j hj
    have he := DFunLike.congr_fun h (cFullCol q β n j)
    simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply, ha j hj, map_smul,
      LinearMap.smul_apply, smul_eq_mul] using he
  · intro h
    apply (cFullBasis hq hβ n).ext
    intro j
    have hj := Nat.le_of_lt_succ j.isLt
    rw [cFullBasis_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, ha j hj, map_smul]
    exact h j hj

/-- Denominator-free polynomial family. -/
theorem continuedCore_functional_iff (hq : 1 < q) (hβ : β ≠ 0) (u : ℂ)
    (W W' : CRow n) (γ : ℂ) :
    W' ∘ₗ (continuedCore q u β n).mulVecLin = γ • W ↔
      ∀ j, j ≤ n → β^n * continuedFactor q u n j * W' (cFullCol q β n j) =
        γ * W (cFullCol q β n j) :=
  basis_criterion hq hβ _ _ (fun _ hj => continuedCore_eigen hq u β hj) W W' γ

/-- The identity for the continued matrix with the common scalar restored.
At a pole of that scalar this uses the field convention for division by zero. -/
theorem continued_functional_iff (hq : 1 < q) (hβ : β ≠ 0) (u : ℂ)
    (W W' : CRow n) (γ : ℂ) :
    W' ∘ₗ (continuedM q u β n).mulVecLin = γ • W ↔
      ∀ j, j ≤ n → β^n * fullEval q u n j * W' (cFullCol q β n j) =
        γ * W (cFullCol q β n j) :=
  basis_criterion hq hβ _ _ (fun _ hj => continued_eigen hq u β hj) W W' γ

/-- Exact scalar criterion for the four original hypergeometric blocks. -/
theorem raw_functional_iff (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (W W' : CRow n) (γ : ℂ) :
    W' ∘ₗ (rawMatrix q u β n).mulVecLin = γ • W ↔
      ∀ j, j ≤ n → β^n * fullEval q u n j * W' (cFullCol q β n j) =
        γ * W (cFullCol q β n j) := by
  rw [rawMatrix_continued hq hu hr, continued_functional_iff hq hβ]

private theorem at_vector {A : Square n} (h : W' ∘ₗ A.mulVecLin = γ • W) (v : CVec n) :
    W' (A *ᵥ v) = γ * W v := DFunLike.congr_fun h v

private theorem compatibility {A B : Square n} {c : ℂ}
    (hab : B * A = c • (1 : Square n)) (hw : W ≠ 0)
    (hf : W' ∘ₗ A.mulVecLin = γ • W) (hr : W ∘ₗ B.mulVecLin = γ' • W') :
    γ * γ' = c := by
  by_contra h
  apply hw
  apply LinearMap.ext
  intro v
  have he := at_vector hr (A *ᵥ v)
  rw [mulVec_mulVec, hab, smul_mulVec, one_mulVec, map_smul, smul_eq_mul, at_vector hf] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  rw [LinearMap.zero_apply, mul_zero]
  linear_combination -he

private theorem reverse_row {A B : Square n} {c : ℂ}
    (hab : A * B = c • (1 : Square n)) (hg : γ ≠ 0)
    (hf : W' ∘ₗ A.mulVecLin = γ • W) (hc : γ * γ' = c) :
    W ∘ₗ B.mulVecLin = γ' • W' := by
  apply LinearMap.ext
  intro v
  have he := at_vector hf (B *ᵥ v)
  rw [mulVec_mulVec, hab, smul_mulVec, one_mulVec, map_smul, smul_eq_mul, ← hc, mul_assoc] at he
  exact mul_left_cancel₀ hg he.symm

/-- Necessity of the product normalization when W is nonzero. -/
theorem continued_compatibility (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0) (hw : W ≠ 0)
    (hf : W' ∘ₗ (continuedM q u β n).mulVecLin = γ • W)
    (hr : W ∘ₗ (continuedM q u⁻¹ β n).mulVecLin = γ' • W') :
    γ * γ' = (β^n * fullLambdaZero q u n) * (β^n * fullLambdaZero q u⁻¹ n) := by
  have hi := continued_inversion hq hβ (inv_ne_zero hu) n
  rw [inv_inv, mul_comm (β^n * fullLambdaZero _ _ _)] at hi
  exact compatibility hi hw hf hr

/-- The forward equation and normalization imply the reverse equation
when the forward scalar is nonzero. No assumption on γ' is needed. -/
theorem continued_reverse (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0) (hg : γ ≠ 0)
    (hf : W' ∘ₗ (continuedM q u β n).mulVecLin = γ • W)
    (hc : γ * γ' = (β^n * fullLambdaZero q u n) * (β^n * fullLambdaZero q u⁻¹ n)) :
    W ∘ₗ (continuedM q u⁻¹ β n).mulVecLin = γ' • W' :=
  reverse_row (continued_inversion hq hβ hu n) hg hf hc

theorem raw_compatibility (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (hi : Full.Regular q (u⁻¹*q/(q:ℂ)^n) n)
    (hw : W ≠ 0) (hf : W' ∘ₗ (rawMatrix q u β n).mulVecLin = γ • W)
    (hb : W ∘ₗ (rawMatrix q u⁻¹ β n).mulVecLin = γ' • W') :
    γ * γ' = (β^n * fullLambdaZero q u n) * (β^n * fullLambdaZero q u⁻¹ n) := by
  rw [rawMatrix_continued hq hu hr] at hf
  rw [rawMatrix_continued hq (inv_ne_zero hu) hi] at hb
  exact continued_compatibility hq hβ hu hw hf hb

theorem raw_reverse (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (hi : Full.Regular q (u⁻¹*q/(q:ℂ)^n) n)
    (hg : γ ≠ 0) (hf : W' ∘ₗ (rawMatrix q u β n).mulVecLin = γ • W)
    (hc : γ * γ' = (β^n * fullLambdaZero q u n) * (β^n * fullLambdaZero q u⁻¹ n)) :
    W ∘ₗ (rawMatrix q u⁻¹ β n).mulVecLin = γ' • W' :=
  reverse_row (raw_inversion hq hβ hu hr hi) hg hf hc

namespace Local

variable {R S : Type*} [CommRing R] [CommRing S] [Fintype R] [Fintype S]
  [DecidableEq R] [DecidableEq S]

/-- One weight function on symmetric matrices for each coordinate. -/
def weightedRow (ψ : AddChar R ℂ) (C : Matrix (Fin n) (Fin n) R)
    (w : Fin (n+1) → Sym n R → ℂ) : CRow n :=
  ∑ i : Fin (n+1), weightedSum ψ C (w i) • (LinearMap.proj i : CRow n)

/-- A finite linear combination of weights may be taken inside the sum. -/
theorem weightedRow_apply (ψ : AddChar R ℂ) (C : Matrix (Fin n) (Fin n) R)
    (w : Fin (n+1) → Sym n R → ℂ) (v : CVec n) :
    weightedRow ψ C w v = weightedSum ψ C (fun A => ∑ i, v i * w i A) := by
  simp only [weightedRow, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, weightedSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem weightedRow_single (ψ : AddChar R ℂ) (C : Matrix (Fin n) (Fin n) R)
    (w : Fin (n+1) → Sym n R → ℂ) (i : Fin (n+1)) :
    weightedRow ψ C w (Pi.single i 1) = weightedSum ψ C (w i) := by
  simp [weightedRow_apply, Pi.single_apply, ite_mul]

/-- The weight of the j-th q-Krawtchouk component. -/
def columnWeight (q : ℝ) (β : ℂ) (w : Fin (n+1) → Sym n R → ℂ) (j : ℕ) (A : Sym n R) : ℂ :=
  ∑ i : Fin (n+1), cFullCol q β n j i * w i A

theorem weightedRow_column (ψ : AddChar R ℂ) (C : Matrix (Fin n) (Fin n) R)
    (w : Fin (n+1) → Sym n R → ℂ) (q : ℝ) (β : ℂ) (j : ℕ) :
    weightedRow ψ C w (cFullCol q β n j) = weightedSum ψ C (columnWeight q β w j) :=
  weightedRow_apply ψ C w _

/-- The two sums may live at different finite levels, with different
characters and coefficient matrices. This is an equivalence of equations. -/
theorem weighted_functional_iff (hq : 1 < q) (hβ : β ≠ 0) (u : ℂ)
    (ψ : AddChar R ℂ) (ψ' : AddChar S ℂ)
    (C : Matrix (Fin n) (Fin n) R) (C' : Matrix (Fin n) (Fin n) S)
    (w : Fin (n+1) → Sym n R → ℂ) (w' : Fin (n+1) → Sym n S → ℂ) (γ : ℂ) :
    weightedRow ψ' C' w' ∘ₗ (continuedM q u β n).mulVecLin = γ • weightedRow ψ C w ↔
      ∀ j, j ≤ n →
        β^n * fullEval q u n j * weightedSum ψ' C' (columnWeight q β w' j) =
          γ * weightedSum ψ C (columnWeight q β w j) := by
  rw [continued_functional_iff hq hβ]
  simp only [weightedRow_column]

theorem weighted_raw_functional_iff (hq : 1 < q) (hβ : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (ψ : AddChar R ℂ) (ψ' : AddChar S ℂ)
    (C : Matrix (Fin n) (Fin n) R) (C' : Matrix (Fin n) (Fin n) S)
    (w : Fin (n+1) → Sym n R → ℂ) (w' : Fin (n+1) → Sym n S → ℂ) (γ : ℂ) :
    weightedRow ψ' C' w' ∘ₗ (rawMatrix q u β n).mulVecLin = γ • weightedRow ψ C w ↔
      ∀ j, j ≤ n →
        β^n * fullEval q u n j * weightedSum ψ' C' (columnWeight q β w' j) =
          γ * weightedSum ψ C (columnWeight q β w j) := by
  rw [rawMatrix_continued hq hu hr, weighted_functional_iff hq hβ]

end Local
end RamifiedSiegelSeries
