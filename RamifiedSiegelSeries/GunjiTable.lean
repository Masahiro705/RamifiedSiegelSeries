module

public import RamifiedSiegelSeries.GunjiRecursion
public import RamifiedSiegelSeries.PadicGunji

/-!
# Reconstructing all the standard sections by degree descent

Start with the vector (1) in degree zero. At each step use the two
vectors at σ and σ−1 in degree one less. Apply C just once in the
final dimension. The inputs are ordered from largest valuation to
smallest so that the recursion simply takes tails.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Gunji Matrix Filter
open scoped Topology

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} [Finite (Level π 1)]
    {ψ : AddChar F ℂ}

def gunjiTable (hψ : ConductorZero π ψ) (ω : F → ℂ) (z : ℂ) :
    (n : ℕ) → (Fin n → ℕ) → (Fin n → O) → ℂ → CVec n :=
  Nat.rec (motive := fun n => (Fin n → ℕ) → (Fin n → O) → ℂ → CVec n)
    (fun _ _ _ _ => 1) fun m prev A α σ =>
    let q : ℂ := Nat.card (Level π 1)
    let X := gunjiX π σ
    let L := prev (Fin.tail A) (Fin.tail α)
    let h := gunjiStep hψ ω z (Fin.tail A) (Fin.tail α) (α 0) (A 0) σ
    fun i => ((X^2-q^(i.val+1)) * Fin.cases 0 (L (σ-1)) i -
      X^2 * h * Fin.lastCases 0 (L σ) i) / (X^2-q^(m+2))

namespace PadicModel
variable {p : ℕ} [Fact p.Prime] {ψ : AddChar ℚ_[p] ℂ} {ω : ℚ_[p] → ℂ} {z : ℂ}
    (h2 : p ≠ 2) (hψ : ConductorZero (p : ℤ_[p]) ψ) (hω : TameQuadratic (p : ℤ_[p]) ω)
    (hsq : ∀ x, x ≠ 0 → ω x^2 = 1) (hz : z^2 = (p:ℂ))

include h2 hω hsq hz in
theorem characteristic_table {n : ℕ} (A : Fin n → ℕ) (α : Fin n → ℤ_[p])
    (hA : Antitone A) (hα : ∀ i, IsUnit (α i)) (s : ℂ) :
    ∀ᶠ σ in 𝓝[≠] s,
      characteristicSeries (p : ℤ_[p]) (measure p n) ψ
        (diagonal (diagonalData (p : ℤ_[p]) A α)) ω σ = gunjiTable hψ ω z n A α σ := by
  have hp := PadicInt.irreducible_p (p := p)
  have hl (k : ℕ) := haarLattice_measurable k (integer_open p)
  induction n generalizing s with
  | zero =>
    refine Eventually.of_forall fun t => ?_
    funext i
    rw [show i = Fin.last 0 by omega,gunjiTable,characteristicSeries,mulVec,dotProduct,
      Fin.sum_univ_castSucc]
    simp [uncenteredSeries]
    exact siegelSeries_last (hl 0) (volume p 0) hp hψ hω _ _
  | succ m ih =>
    have hA' : Antitone (Fin.tail A) := fun i j hij => hA (Nat.succ_le_succ (show i.val ≤ j.val from hij))
    have hα' : ∀ i, IsUnit (Fin.tail α i) := fun i => hα i.succ
    have hb (i : Fin m) : Fin.tail A i ≤ A 0 := hA (Fin.zero_le i.succ)
    obtain ⟨β,hβ⟩ := exists_beta (ω (-1)/(Nat.card (Level (p : ℤ_[p]) 1) : ℂ))
    have hz' : z^2 = (Nat.card (Level (p : ℤ_[p]) 1) : ℂ) := by rw [residue_card,hz]
    have hr := characteristic_recursion (hl (m+1)) (volume p (m+1)) (hl m) (volume p m)
      hp (two_unit p h2) hψ hω hz' hα' (hα 0) hb hsq hβ s
    have he : diagonal (diagonalData (p : ℤ_[p]) A α) =
        raiseForm (p : ℤ_[p]) (Fin.tail A) (Fin.tail α) (α 0) (A 0) := by
      unfold raiseForm
      exact congrArg diagonal (Fin.cons_self_tail (diagonalData (p : ℤ_[p]) A α)).symm
    filter_upwards [hr,ih _ _ hA' hα' s,
      (tendsto_sub_punctured s 1).eventually (ih _ _ hA' hα' (s-1))] with t ht h1 h2'
    funext i
    rw [he,ht.2 i,h1,h2']
    rfl

/-- One choice of characters works simultaneously in every degree.
The right hand side is a recursion in the degree followed by a single
explicit triangular multiplication. -/
theorem siegel_by_descent (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) :
    ∃ (ψ : AddChar ℚ_[p] ℂ) (ω : ℚ_[p] → ℂ) (z : ℂ) (hψ : ConductorZero (p : ℤ_[p]) ψ),
      TameQuadratic (p : ℤ_[p]) ω ∧ (∀ x, x ≠ 0 → ω x^2 = 1) ∧ ω (p : ℚ_[p]) = 1 ∧
      z^2 = (p:ℂ) ∧
      ∀ (n : ℕ) (A : Fin n → ℕ) (α : Fin n → ℤ_[p]), Antitone A → (∀ i, IsUnit (α i)) →
      ∀ s : ℂ, ∀ᶠ σ in 𝓝[≠] s,
        uncenteredSeries (p : ℤ_[p]) (measure p n) ψ
          (diagonal (diagonalData (p : ℤ_[p]) A α)) ω σ =
          Gunji.C p ((p:ℂ)^σ) (ω (-1)) n *ᵥ gunjiTable hψ ω z n A α σ := by
  have hp := PadicInt.irreducible_p (p := p)
  obtain ⟨ψ,hψ⟩ := exists_conductorZero ℚ_[p] hp
  obtain ⟨ω,hω,hsq,hpval⟩ := exists_tameQuadratic ℚ_[p] hp (two_unit p h2)
  obtain ⟨z,hz⟩ := exists_beta (p:ℂ)
  refine ⟨ψ,ω,z,hψ,hω,hsq,hpval,hz,?_⟩
  intro n A α hA hα s
  have hm := residue_card_gt_one (π := (p : ℤ_[p]))
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal ℤ_[p])
  filter_upwards [characteristic_table h2 hψ hω hsq hz A α hA hα s,
    (tendsto_sub_punctured s (((n:ℂ)+1)/2)).eventually
      (gunji_generic hm n (center n s))] with t ht hg
  have hreg : Regular (p:ℂ) ((p:ℂ)^t) n := by
    intro k _ hk
    simpa only [Complex.ofReal_natCast,residue_card,sub_add_cancel]
      using hg.2.2.2.1 k (by omega)
  have hq : Good (p:ℂ) := by
    simpa using good_of_real (show 1 < (p:ℝ) by exact_mod_cast (Fact.out : p.Prime).one_lt)
  rw [← ht,characteristicSeries,gunjiX,residue_card,mulVec_mulVec,
    C_mul_B _ (hreg.simple hq),one_mulVec]

end PadicModel
end RamifiedSiegelSeries.Local
