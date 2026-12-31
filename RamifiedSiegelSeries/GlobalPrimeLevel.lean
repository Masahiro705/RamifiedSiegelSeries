module

public import RamifiedSiegelSeries.GlobalParity

/-!
# Prime level and the full determinant exponent

The spherical height is the square of a volume, hence X = p^(2s).
Changing the unramified part of the inducing parameter leaves the
coefficient of each integral representative unchanged.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Local Local.PadicModel GlobalHecke

variable {n : ℕ} (p : ℕ) [Fact p.Prime] (ω : ℚ_[p] → ℂ)
    (i : Fin (n+1)) (g : Sp n ℝ) (s : ℂ)

def levelSeries := globalize (sectionAt (p:ℤ_[p]) ω (center n (2*s)) i) g s

def levelAction := globalize (induced p (sectionAt (p:ℤ_[p]) ω (center n (2*s)) i)) g s

variable {ω} (hω : TameQuadratic (p:ℤ_[p]) ω)

include hω in
theorem levelSeries_eq :
    levelSeries p ω i g s = cusp (p:ℤ_[p]) ω i g s := by
  have hp := PadicInt.irreducible_p (p := p)
  have hm := inverseNorm_spec ℚ_[p] hp
  have ht := hω.inducing_tame hp hm n (center n (2*s))
  exact congrFun (congrFun (cusp_parameter hp ht.unitParameter ht.2.1 ht.2.2.1
    i hω.unitParameter hω.2.1 hω.2.2.1 (fun _ ha => inducing_unit hm _ _ ha)) g) s

include hω in
theorem levelSeries_diff : DifferentiableOn ℂ (levelSeries p ω i g) (domain n) := by
  rw [show levelSeries p ω i g = _ from funext (levelSeries_eq p i g · hω)]
  exact cusp_diff PadicInt.irreducible_p hω.unitParameter hω.2.1 hω.2.2.1 i g

theorem trivialSeries_eq :
    levelSeries p 1 i g s = cusp (p:ℤ_[p]) (centered (p:ℤ_[p]) (1:ℚ_[p] → ℂ) n 0) i g s := by
  have hp := PadicInt.irreducible_p (p := p)
  have ht (z : ℂ) := Trivial.unitParameter ℚ_[p] hp n z
  have hu (z : ℂ) := Trivial.tame ℚ_[p] hp n z
  have hq (z : ℂ) (t : ℤ_[p]) (ha : IsUnit t) :
      centered (p:ℤ_[p]) (1:ℚ_[p] → ℂ) n z (algebraMap ℤ_[p] ℚ_[p] t)^2 = 1 := by
    rw [Trivial.unit hp _ _ ha,one_pow]
  let u := center n (2*s)
  exact congrFun (congrFun (cusp_parameter hp (ht u) (hu u) (hq u) i
    (ht 0) (hu 0) (hq 0) (fun t ha => by rw [Trivial.unit hp _ _ ha,Trivial.unit hp _ _ ha])) g) s

theorem trivialSeries_diff : DifferentiableOn ℂ (levelSeries p 1 i g) (domain n) := by
  have hp := PadicInt.irreducible_p (p := p)
  rw [show levelSeries p 1 i g = _ from funext (trivialSeries_eq p i g)]
  exact cusp_diff hp (Trivial.unitParameter ℚ_[p] hp n 0) (Trivial.tame ℚ_[p] hp n 0)
    (fun t ht => by rw [Trivial.unit hp _ _ ht,one_pow]) i g

include hω in
theorem levelAction_quadratic (h2 : p ≠ 2) (hπ : ω (p:ℚ_[p]) = 1) (hs : s ∈ domain n) :
    levelAction p ω i g s =
      ∑ t, Gunji.M p ((p:ℂ)^(2*s)) (ω (-1)) n i t * levelSeries p ω t g s := by
  have hp := PadicInt.irreducible_p (p := p)
  have ht : TameQuadratic (p:ℤ_[p]) (centered (p:ℤ_[p]) ω n (center n (2*s))) :=
    hω.inducing_tame hp (inverseNorm_spec ℚ_[p] hp) _ _
  rw [← uniformizer_parameter p ω (by simpa using hπ) n (2*s),← centered_neg_one hp ω n (center n (2*s))]
  exact global_quadratic hp (two_unit p h2) g hs (digitEquivalence p) rfl i ht

theorem levelAction_trivial (h2 : p ≠ 2) (hs : s ∈ domain n) :
    levelAction p 1 i g s =
      ∑ t, Gunji.Trivial.M p ((p:ℂ)^(2*s)) n i t * levelSeries p 1 t g s := by
  let : ∀ k, Fintype (Level (p:ℤ_[p]) k) := enumeration p
  rw [← uniformizer_parameter p 1 rfl n (2*s)]
  exact global_trivial PadicInt.irreducible_p (two_unit p h2) g hs (digitEquivalence p)
    rfl i ℚ_[p] (center n (2*s))

end RamifiedSiegelSeries.Spherical
