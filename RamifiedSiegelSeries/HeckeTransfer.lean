module

public import RamifiedSiegelSeries.HeckeState
public import RamifiedSiegelSeries.HeckeInvariant
public import RamifiedSiegelSeries.SpectralRatio
public import RamifiedSiegelSeries.WeylLaurent

/-! # The finite matrix for the normalized Hecke action -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Fintype (Level π 2)] [DecidableEq (Level π 2)] {χ : F → ℂ} {f : Block n F → ℂ}

theorem PrincipalSection.step (hf : PrincipalSection π χ f) (hp : Irreducible π) :
    PrincipalSection π χ (transfer π χ f) := by
  constructor
  · intro k hk h g
    rw [transfer,transfer,(hf.1.hecke_map hp) k hk h]
  · intro A B D h x
    unfold transfer hecke
    simp_rw [Matrix.mul_assoc, hf.2 _ _ _ h, ← Finset.mul_sum]
    exact mul_left_comm _ _ _

theorem PrincipalSection.steps (hf : PrincipalSection π χ f) (hp : Irreducible π) (k : ℕ) :
    PrincipalSection π χ ((transfer π χ)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.step hp

variable [Finite (Level π 1)]

def spectralVar (π : O) [Finite (Level π 1)] (s : ℂ) : ℂ :=
  (Nat.card (Level π 1) : ℂ)^(-s)

omit [Fintype (Level π 2)] [DecidableEq (Level π 2)] in
theorem centered_isRatio (hp : Irreducible π) (ω : F → ℂ) (n : ℕ) {x : F} (hx : x ≠ 0) :
    IsRatio (spectralVar π) Set.univ (fun s => centered π ω n s x) := by
  obtain ⟨P,D,hD,hP⟩ := centered_laurent hp ω n hx
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact ⟨P,D,fun s _ => hD _ (Complex.cpow_ne_zero_iff.mpr (.inl hq)),fun s _ => hP s⟩

variable [Fintype (State π n)]

theorem transfer_matrix (hp : Irreducible π) (ht : IsUnit (2:O)) (ω : F → ℂ) :
    ∃ A : ℂ → Matrix (State π n) (State π n) ℂ,
      (∀ i j, IsRatio (spectralVar π) Set.univ (fun s => A s i j)) ∧
      ∀ (s : ℂ) (f : Block n F → ℂ), PrincipalSection π (centered π ω n s) f →
        stateValues π (transfer π (centered π ω n s) f) = A s *ᵥ stateValues π f := by
  choose j d hd he using (step_decomposition (n := n) F hp ht)
  let c := (algebraMap O F π ^ n)⁻¹
  let a (s : ℂ) (i k : State π n) (X : Sym n (Level π 2)) : ℂ :=
    if j i X = k then centered π ω n s (d i X) else 0
  let A (s : ℂ) := Matrix.of fun i k : State π n =>
    centered π ω n s c * ∑ X, a s i k X
  refine ⟨A,fun i k => ?_,fun s f hf => ?_⟩
  · have hc : c ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero))
    refine (centered_isRatio hp ω n hc).mul (IsRatio.sum (a := fun s X => a s i k X) ?_)
    intro X
    by_cases hx : j i X = k
    · simp only [a,ite_eq_left hx]
      exact centered_isRatio hp ω n (hd i X)
    · simp only [a,ite_eq_right hx]
      exact IsRatio.const _
  · funext i
    rw [mulVec, dotProduct]
    simp only [A, of_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    change centered π ω n s c * (∑ X, f (stepArgument F i X)) = _
    congr 1
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [he i X _ _ hf]
    simp [a,ite_mul]

omit [Finite (Level π 1)] in
theorem transfer_powers (hp : Irreducible π) {A : Matrix (State π n) (State π n) ℂ}
    (ha : ∀ g : Block n F → ℂ, PrincipalSection π χ g →
      stateValues π (transfer π χ g) = A *ᵥ stateValues π g)
    (hf : PrincipalSection π χ f) (k : ℕ) :
    stateValues π ((transfer π χ)^[k] f) = A^k *ᵥ stateValues π f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ha _ (hf.steps hp k), ih, mulVec_mulVec, pow_succ']

end RamifiedSiegelSeries.Local
