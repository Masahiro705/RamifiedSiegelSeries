module

public import RamifiedSiegelSeries.GlobalHeckeEigen
public import RamifiedSiegelSeries.GunjiInteger

/-!
# The two matrices and their eigensections over ℚₚ

For each odd prime one quadratic character works for every degree and
parameter. The exponent σ includes the modulus shift. Thus the variable X
of the finite matrices is p^σ, in the normalization omitting the common
weight scalar.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.PadicModel
open Matrix GlobalHecke

variable (p : ℕ) [Fact p.Prime]

def digitEquivalence : ZMod p ≃+* Level (p : ℤ_[p]) 1 := by
  have e := (levelEquivZMod p 1).symm
  rw [pow_one] at e
  exact e

theorem uniformizer_parameter (ω : ℚ_[p] → ℂ)
    (hu : ω (algebraMap ℤ_[p] ℚ_[p] p) = 1) (n : ℕ) (σ : ℂ) :
    centered (p : ℤ_[p]) ω n (center n σ) (algebraMap ℤ_[p] ℚ_[p] p) = (p:ℂ)^σ := by
  have hp := PadicInt.irreducible_p (p := p)
  have h := (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr hp.ne_zero
  rw [centered_shift _ _ _ h,hu,one_mul,(inverseNorm_spec ℚ_[p] hp).2.2,residue_card,
    Complex.ofReal_natCast]

theorem padic_quadratic_action (h2 : p ≠ 2) :
    ∃ ω : ℚ_[p] → ℂ, TameQuadratic (p : ℤ_[p]) ω ∧
      (∀ x, x ≠ 0 → ω x ^ 2 = 1) ∧ ω (p : ℚ_[p]) = 1 ∧
      ∀ (n : ℕ) (σ : ℂ),
      let f := fun i : Fin (n+1) => sectionAt (p : ℤ_[p]) ω (center n σ) i
      let X := (p:ℂ)^σ
      (∀ i g, g ∈ symplecticGroup (Fin n) ℚ_[p] →
        induced p (f i) g = ∑ j, Gunji.M p X (ω (-1)) n i j * f j g) ∧
      (Gunji.Simple p X n → EigenSections p (Gunji.eigen p X n)
        (Gunji.B p X (ω (-1)) n) (Gunji.C p X (ω (-1)) n) f) := by
  have hp := PadicInt.irreducible_p (p := p)
  have ht := two_unit p h2
  obtain ⟨ω,hω,hsq,hu⟩ := exists_tameQuadratic ℚ_[p] hp ht
  refine ⟨ω,hω,hsq,by simpa using hu,?_⟩
  intro n σ f X
  have hχ := hω.inducing_tame hp (inverseNorm_spec ℚ_[p] hp) n (center n σ)
  change TameQuadratic (p : ℤ_[p]) (centered (p : ℤ_[p]) ω n (center n σ)) at hχ
  unfold X
  rw [← uniformizer_parameter p ω hu n σ,← centered_neg_one hp ω n (center n σ)]
  exact ⟨fun i _ h => induced_quadratic (digitEquivalence p) rfl hp ht hχ i h,
    fun hs => eigen_quadratic (digitEquivalence p) rfl hp ht hχ hs⟩

theorem padic_trivial_action (h2 : p ≠ 2) (n : ℕ) (σ : ℂ) :
    let f := fun i : Fin (n+1) => sectionAt (p : ℤ_[p]) (1 : ℚ_[p] → ℂ) (center n σ) i
    let X := (p:ℂ)^σ
    (∀ i g, g ∈ symplecticGroup (Fin n) ℚ_[p] →
      induced p (f i) g = ∑ j, Gunji.Trivial.M p X n i j * f j g) ∧
    (Gunji.Trivial.Generic p X n → EigenSections p (Gunji.eigen p X n)
      (Gunji.Trivial.B p X n) (Gunji.Trivial.C p X n) f) := by
  let : ∀ k, Fintype (Level (p : ℤ_[p]) k) := enumeration p
  have hp := PadicInt.irreducible_p (p := p)
  have ht := two_unit p h2
  intro f X
  unfold X
  rw [← uniformizer_parameter p 1 rfl n σ]
  exact ⟨fun i _ h => induced_trivial (digitEquivalence p) rfl hp ht (center n σ) i h,
    fun hs => eigen_trivial (digitEquivalence p) rfl hp ht (center n σ) hs⟩

end RamifiedSiegelSeries.Local.PadicModel
