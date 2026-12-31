module

public import RamifiedSiegelSeries.FlagIndependenceLimit

/-!
# Linear independence of the actual prime-level Eisenstein series

At fixed s in the domain of absolute convergence, the leading coefficients
on the rays at the partial Weyl representatives form the identity matrix.
This applies to either even character. In degree two the full initial
half-plane Re(s) > 3/2 is available.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.CuspLimit
open Matrix Finset Filter Topology Local

variable {p n : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}
    (hω : PrimeCharacter p ω) (he : ω (-1) = 1) {s : ℂ}

def representative (i : Fin (n+1)) : Sp n ℤ := ⟨weyl ℤ i,weyl_symplectic ℤ i⟩

def cuspRay (i : Fin (n+1)) := ray (representative i)

include hω he in
theorem weight_coset (i : Fin (n+1)) (γ : Sp n ℤ) :
    let c : Coset n := Quotient.mk _ γ
    Spherical.weight (p:ℤ_[p]) ω i c.out = Spherical.weight (p:ℤ_[p]) ω i γ := by
  intro c
  have e : (Quotient.mk _ γ : Coset n) = Quotient.mk _ c.out := (Quotient.out_eq c).symm
  have hp := PadicInt.irreducible_p (p := p)
  rcases (coset_iff γ c.out).mp e with h|h
  · exact weight_eq hp hω.unitParameter hω.tame hω.square i h
  rw [weight_neg hp hω.unitParameter hω.tame hω.square i h,he,one_mul]

include hω in
theorem weight_representative (i j : Fin (n+1)) :
    Spherical.weight (p:ℤ_[p]) ω i (representative j) = if j=i then 1 else 0 := by
  have hp := PadicInt.irreducible_p (p := p)
  have h := (standardSection_standard hp.not_isUnit hω.unitParameter hω.tame hω.square i).weyl_apply hp j
  rw [weyl_map] at h
  change standardSection _ _ _ ((weyl ℤ j).map (algebraMap ℤ ℚ_[p])) = _
  rw [weyl_map]
  exact h

include hω he

theorem leading (hs : 0 < s.re)
    (ha : ∀ g : Sp n ℝ, Summable (fun v : oriented n => summand (metric g) s v.val))
    (hc : ∀ i : Fin (n+1), ∀ g : Sp n ℝ, levelSeries p ω i g s =
      ∑' c : Coset n, Spherical.weight (p:ℤ_[p]) ω i c.out * (volSq c.out g : ℂ)^(-s))
    (i j : Fin (n+1)) :
    Tendsto (fun t => (scale n t:ℂ)^(-s) * levelSeries p ω i (cuspRay j t) s)
      atTop (𝓝 (if j=i then 1 else 0)) := by
  have h := coset_limit (representative j) hs (ha _)
    (fun c => Spherical.weight (p:ℤ_[p]) ω i c.out)
    (fun c => weight_norm PadicInt.irreducible_p hω.unitParameter hω.tame hω.square i c.out)
  rw [weight_coset hω he i (representative j),weight_representative hω] at h
  simp only [hc,cuspRay]
  exact h

theorem leading_general (hn : 0 < n) (hs : s ∈ domain n) (i j : Fin (n+1)) :
    Tendsto (fun t => (scale n t:ℂ)^(-s) * levelSeries p ω i (cuspRay j t) s)
      atTop (𝓝 (if j=i then 1 else 0)) := by
  have hs' : 0 < s.re := lt_of_le_of_lt (by positivity : (0:ℝ) ≤
    (Fintype.card (Choice n):ℝ)/2) hs
  refine leading hω he hs' (fun g => summable (metric_pos g) hs) ?_ i j
  intro k g
  rw [levelSeries_cusp hω,cusp_even PadicInt.irreducible_p hω.unitParameter hω.tame hω.square
    k g hn hs he]

theorem leading_two (hs : s ∈ domain₂) (i j : Fin (2+1)) :
    Tendsto (fun t => (scale 2 t:ℂ)^(-s) * levelSeries p ω i (cuspRay j t) s)
      atTop (𝓝 (if j=i then 1 else 0)) :=
  leading hω he (lt_trans (by norm_num : (0:ℝ) < 3/2) hs)
    (fun g => degree_two_absolute (metric_pos g) hs)
    (fun k g => levelSeries_even_two hω k g he hs) i j

omit hω he in
theorem independent_of_leading
    (h : ∀ i j : Fin (n+1), Tendsto
      (fun t => (scale n t:ℂ)^(-s) * levelSeries p ω i (cuspRay j t) s)
      atTop (𝓝 (if j=i then 1 else 0))) :
    LinearIndependent ℂ (fun i : Fin (n+1) => fun g => levelSeries p ω i g s) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have ht := tendsto_finsetSum univ (fun i _ => (h i j).const_mul (a i))
  have heq (t : ℕ) : (∑ i, a i * ((scale n t:ℂ)^(-s) * levelSeries p ω i (cuspRay j t) s)) = 0 := by
    have he := congrFun ha (cuspRay j t)
    rw [Finset.sum_apply] at he
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    simp only [mul_left_comm (a _) ((scale n t:ℂ)^(-s)),← mul_sum,he,mul_zero]
  symm
  simpa [heq] using ht

theorem independent_general (hn : 0 < n) (hs : s ∈ domain n) :
    LinearIndependent ℂ (fun i : Fin (n+1) => fun g => levelSeries p ω i g s) :=
  independent_of_leading (leading_general hω he hn hs)

theorem independent_two (hs : s ∈ domain₂) :
    LinearIndependent ℂ (fun i : Fin (2+1) => fun g => levelSeries p ω i g s) :=
  independent_of_leading (leading_two hω he hs)

omit hω in
theorem quadratic_independent_two (h : TameQuadratic (p:ℤ_[p]) ω) (hs : s ∈ domain₂) :
    LinearIndependent ℂ (fun i : Fin (2+1) => fun g => levelSeries p ω i g s) :=
  independent_two (Or.inl h) he hs

end RamifiedSiegelSeries.Spherical.CuspLimit
