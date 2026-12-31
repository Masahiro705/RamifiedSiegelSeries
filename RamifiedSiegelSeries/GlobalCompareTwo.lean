module

public import RamifiedSiegelSeries.GlobalCompareHecke
public import RamifiedSiegelSeries.GlobalDegreeTwo

/-! # The classical Hecke identities throughout Re(s) > 3/2 in genus two -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Local Local.PadicModel GlobalHecke

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {χ : F → ℂ}
    (hp : Irreducible π) (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)
    (i : Fin (2+1)) (g : Sp 2 ℝ) {s : ℂ}

include hp hm hn hq in
theorem cusp_summable_two (hs : s ∈ domain₂) :
    Summable (fun v : oriented 2 =>
      finitePart (standardSection π χ i) v * summand (metric g) s v.val) := by
  refine Summable.of_norm_bounded (degree_two_absolute (metric_pos g) hs).norm fun v => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (finitePart_bound hp hm hn hq i v)

include hp hm hn hq in
theorem cusp_diff_two : DifferentiableOn ℂ (cusp π χ i g) domain₂ := by
  have hf : ((2:ℕ).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  exact ((differentiable_id.const_cpow (.inl hf)).div_const _).differentiableOn.mul
    (degree_two_diff (metric_pos g) _ (finitePart_bound hp hm hn hq i))

include hp hm hn hq in
theorem classicalUp_expansion_two {p : ℕ} [Fact p.Prime] (hp' : (p:F) ≠ 0)
    (hχ : χ (p:F) = (p:ℂ)^(2*s)) (hs : s ∈ domain₂)
    (a : Fin (2+1) → ℂ) (ha : ∀ x ∈ Sp 2 F, induced p (standardSection π χ i) x =
      ∑ j, a j * standardSection π χ j x) :
    (p:ℂ)^((2:ℂ)*s) * classicalUp p (fun x => cusp π χ i x s) g =
      ∑ j, a j * cusp π χ j g s := by
  have he (v : oriented 2) :
      finitePart (induced p (standardSection π χ i)) v * summand (metric g) s v.val =
      ∑ j, a j * (finitePart (standardSection π χ j) v * summand (metric g) s v.val) := by
    simp only [finitePart,ha _ (cast_symplectic F _),Finset.sum_mul,mul_assoc]
  have hsum (j) (_ : j ∈ Finset.univ) := (cusp_summable_two hp hm hn hq j g hs).mul_left (a j)
  have h := globalize_induced g hp' hm (standardSection_standard hp.not_isUnit hm hn hq i).1
    hχ (fun x => cusp_summable_two hp hm hn hq i x hs)
  rw [Nat.cast_ofNat] at h
  unfold cusp
  rw [← h]
  unfold globalize weighted
  simp_rw [he]
  rw [Summable.tsum_finsetSum hsum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [tsum_mul_left,mul_left_comm]

variable (p : ℕ) [Fact p.Prime] {ω : ℚ_[p] → ℂ}

theorem levelSeries_diff_two (hω : TameQuadratic (p:ℤ_[p]) ω) :
    DifferentiableOn ℂ (levelSeries p ω i g) domain₂ := by
  rw [show levelSeries p ω i g = _ from funext (levelSeries_eq p i g · hω)]
  exact cusp_diff_two PadicInt.irreducible_p hω.unitParameter hω.2.1 hω.2.2.1 i g

theorem trivialSeries_diff_two : DifferentiableOn ℂ (levelSeries p 1 i g) domain₂ := by
  have hp := PadicInt.irreducible_p (p := p)
  rw [show levelSeries p 1 i g = _ from funext (trivialSeries_eq p i g)]
  exact cusp_diff_two hp (Trivial.unitParameter ℚ_[p] hp 2 0) (Trivial.tame ℚ_[p] hp 2 0)
    (fun t ht => by rw [Trivial.unit hp _ _ ht,one_pow]) i g

theorem classicalUp_quadratic_two (hω : TameQuadratic (p:ℤ_[p]) ω) (h2 : p ≠ 2)
    (hπ : ω (p:ℚ_[p]) = 1) (hs : s ∈ domain₂) :
    (p:ℂ)^(2*s) * classicalUp p (fun x => levelSeries p ω i x s) g =
      ∑ t, Gunji.M p ((p:ℂ)^(2*s)) (ω (-1)) 2 i t * levelSeries p ω t g s := by
  have hp := PadicInt.irreducible_p (p := p)
  let χ := centered (p:ℤ_[p]) ω 2 (center 2 (2*s))
  have ht : TameQuadratic (p:ℤ_[p]) χ := hω.inducing_tame hp (inverseNorm_spec ℚ_[p] hp) _ _
  have hu := uniformizer_parameter p ω (by simpa using hπ) 2 (2*s)
  refine classicalUp_expansion_two hp ht.unitParameter ht.2.1 ht.2.2.1 i g
    (p := p) (by exact_mod_cast (Fact.out : p.Prime).ne_zero) (by simpa using hu) hs
    (fun t => Gunji.M p ((p:ℂ)^(2*s)) (ω (-1)) 2 i t) ?_
  intro x hx
  rw [← hu,← centered_neg_one hp ω 2 (center 2 (2*s))]
  exact induced_quadratic (digitEquivalence p) rfl hp (two_unit p h2) ht i hx

theorem classicalUp_trivial_two (h2 : p ≠ 2) (hs : s ∈ domain₂) :
    (p:ℂ)^(2*s) * classicalUp p (fun x => levelSeries p 1 i x s) g =
      ∑ t, Gunji.Trivial.M p ((p:ℂ)^(2*s)) 2 i t * levelSeries p 1 t g s := by
  let : ∀ k, Fintype (Level (p:ℤ_[p]) k) := enumeration p
  have hp := PadicInt.irreducible_p (p := p)
  let z := center 2 (2*s)
  have hu := uniformizer_parameter p 1 rfl 2 (2*s)
  refine classicalUp_expansion_two hp (Trivial.unitParameter ℚ_[p] hp 2 z)
    (Trivial.tame ℚ_[p] hp 2 z) (fun t ht => by rw [Trivial.unit hp _ _ ht,one_pow]) i g
    (p := p) (by exact_mod_cast (Fact.out : p.Prime).ne_zero) (by simpa using hu) hs
    (fun t => Gunji.Trivial.M p ((p:ℂ)^(2*s)) 2 i t) ?_
  intro x hx
  rw [← hu]
  exact induced_trivial (digitEquivalence p) rfl hp (two_unit p h2) z i hx

end RamifiedSiegelSeries.Spherical
