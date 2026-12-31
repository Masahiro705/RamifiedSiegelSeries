module

public import RamifiedSiegelSeries.CharacterExistence
public import RamifiedSiegelSeries.StablePolynomial

/-! # A unique interpolating polynomial from a finite residue field

Only the finiteness of the residue field is required. The theorem constructs the
polynomial from the sum at the cutoff and eliminates the auxiliary character
from the statement about representation numbers.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial
variable {O : Type*} [CommRing O] [IsDomain O] {π : O} {n h e : ℕ}

/-- Representation density written without finite enumerations or choices
of characters. The power in the numerator is the number of coefficients. -/
def levelDensity (π : O) (T : Matrix (Fin n) (Fin n) O) (r a : ℕ) : ℂ :=
  (Nat.card {f : HyperMap (Level π r) n a //
    hyperbolicPullback f = quad (reduceMatrix π r T)} : ℂ) *
    (Nat.card (Level π r) : ℂ)^(n*(n+1)/2) / (Nat.card (Level π r) : ℂ)^(2*a*n)

omit [IsDomain O] in
theorem levelDensity_eq (π : O) (T : Matrix (Fin n) (Fin n) O) (r a : ℕ)
    [Fintype (Level π r)] [DecidableEq (Level π r)] :
    levelDensity π T r a = density (reduceMatrix π r T) a := by
  simp only [levelDensity, density, hyperbolicCount, Nat.card_eq_fintype_card]

/-- The interpolation property determines P even among polynomials without
a prescribed degree bound. Its degree is bounded independently of the level. -/
theorem stable_density_polynomial [Finite (Level π 1)] (hπ : π ≠ 0)
    (hm : (Ideal.span {π}).IsMaximal) {T : Matrix (Fin n) (Fin n) O}
    (hb : PolarBound π h T) (he : (2:O) ∣ π^e ∨ h ≤ e) :
    let d := h+1+min h e
    let q := Nat.card (Level π 1)
    ∃ P : ℂ[X], P.natDegree ≤ d*n ∧
      (∀ r, d ≤ r → ∀ a, eval ((1/(q:ℂ))^a) P = levelDensity π T r a) ∧
      (∀ Q : ℂ[X], (∀ a, eval ((1/(q:ℂ))^a) Q = levelDensity π T d a) → Q = P) := by
  classical
  intro d q
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hπ k)
  let _ : ∀ k, DecidableEq (Level π k) := fun _ => Classical.typeDecidableEq _
  obtain ⟨χ,hχ⟩ := exists_primitive hπ hm d
  refine ⟨siegelPolynomial q χ (reduceMatrix π d T), level_degree hπ hm _ _, ?_, ?_⟩
  · intro r hr a
    obtain ⟨ψ,hψ⟩ := exists_primitive hπ hm r
    rw [levelDensity_eq, density_stable hπ hb he (le_refl d) hr hψ]
    exact siegelPolynomial_density hm hχ _ a
  · intro Q hQ
    refine siegelPolynomial_unique hχ (residue_card_gt_one hm)
      (fun S => imageSize_power hm S.val) _ _ fun a => ?_
    rw [hQ, levelDensity_eq]

end RamifiedSiegelSeries.Local
