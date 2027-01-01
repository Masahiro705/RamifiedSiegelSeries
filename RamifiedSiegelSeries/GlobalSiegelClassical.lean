module

public import RamifiedSiegelSeries.GlobalSharpConvergence
public import RamifiedSiegelSeries.GlobalSiegelShift
public import RamifiedSiegelSeries.FlagQuadraticGunji
public import RamifiedSiegelSeries.GlobalPrimeEntire

/-! # The classical series on Siegel upper half space and the real Hecke average -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix Complex
variable {n : ℕ} (z : SiegelPoint n)
open Local Filter Topology

theorem injective_Z : Function.Injective (Z (n := n)) := by
  rintro ⟨⟨X,hX⟩,Y,hY⟩ ⟨⟨U,hU⟩,V,hV⟩ h
  have eq (i j : Fin n) : (X i j : ℂ) + I * Y i j = (U i j : ℂ) + I * V i j :=
    congrFun (congrFun h i) j
  have hu : X = U := by ext i j; simpa using congrArg re (eq i j)
  have hv : Y = V := by ext i j; simpa using congrArg im (eq i j)
  subst U V
  rfl

/-- A function on matrices for use with the double coset API.
Its values outside the Siegel domain never enter the Hecke calculation. -/
def onDomain (f : Sp n ℝ → ℂ) : GlobalHecke.Point n → ℂ :=
  Function.extend Z (fun w => f w.lift) 0

theorem onDomain_Z (f : Sp n ℝ → ℂ) : onDomain f z.Z = f z.lift :=
  injective_Z.extend_apply _ _ _

theorem onDomain_meromorphic {F : Sp n ℝ → ℂ → ℂ} (h : ∀ g, Meromorphic (F g))
    (A : GlobalHecke.Point n) : Meromorphic (fun t => onDomain (fun g => F g t) A) := by
  by_cases ha : ∃ w : SiegelPoint n, w.Z = A
  · obtain ⟨w,rfl⟩ := ha
    simp only [onDomain_Z]
    exact h _
  simp only [onDomain,Function.extend_apply' _ _ A ha,Pi.zero_apply]
  exact Meromorphic.const _

variable (p : ℕ) [Fact p.Prime]

theorem average_eq (f : Sp n ℝ → ℂ) :
    GlobalHecke.average p (onDomain f) z.Z = classicalUp p f z.lift := by
  simp only [GlobalHecke.average,classicalUp,← shift_Z,onDomain_Z,shift_lift_eq]

theorem canonical_eq (ψ : ZMod p →* ℂ) (f : Sp n ℝ → ℂ) :
    GlobalHecke.operator GlobalHecke.canonical ψ 0 (onDomain f) z.Z =
      classicalUp p f z.lift := by
  rw [GlobalHecke.operator_canonical,average_eq]

def term (s : ℂ) (c : Coset n) :=
  (z.Y.det:ℂ)^s / (‖(GlobalHecke.bot c.out.val z.Z).det‖:ℂ)^(2*s)

def cuspTerm (ω : ℚ_[p] → ℂ) (i : Fin (n+1)) (s : ℂ) (c : Coset n) :=
  weight (p:ℤ_[p]) ω i c.out * z.term s c

theorem term_eq (s : ℂ) (c : Coset n) : z.term s c = (volSq c.out z.lift:ℂ)^(-s) :=
  (z.classical_term c.out s).symm

theorem cosets (hn : 0 < n) {s : ℂ} (hs : s ∈ domain n) :
    series z.lift s = ∑' c, z.term s c := by
  simp only [term_eq,series_eq_cosets z.lift hn hs]

/-- The classical normalized summands have the same exact domain. -/
theorem classical_hasSum_iff (hn : 0 < n) (s : ℂ) :
    HasSum (z.term s) (series z.lift s) ↔ ((n:ℝ)+1)/2 < s.re := by
  rw [show z.term s = _ from funext (z.term_eq s)]
  exact series_hasSum_iff hn z.lift s

variable {p} {ω : ℚ_[p] → ℂ} (w : SiegelPoint 2) {s : ℂ}

theorem spherical_sum (hs : s ∈ domain₂) : HasSum (w.term s) (continued₂ w.lift s) :=
  (continued₂_hasSum w.lift hs).congr_fun fun c => w.term_eq s c

theorem trivial_sum (h2 : p ≠ 2) (i : Fin 3) (hs : s ∈ domain₂) :
    HasSum (w.cuspTerm p 1 i s) (PrimeTwo.continued p i w.lift s) := by
  apply (PrimeTwo.continued_hasSum p w.lift h2 i hs).congr_fun
  intro c
  rw [cuspTerm,term_eq]

theorem quadratic_sum (C : QuadraticTwo.Coordinates p ω) (i : Fin 3) (hs : s ∈ domain₂) :
    HasSum (w.cuspTerm p ω i s) (C.E i w.lift s) := by
  apply (C.continued_hasSum w.lift i hs).congr_fun
  intro c
  rw [cuspTerm,term_eq]

open QuadraticTwo PrimeTwo in
theorem classical_quadratic_equation (h2 : p ≠ 2) (hω : TameQuadratic (p:ℤ_[p]) ω)
    (he : ω (-1) = 1) :
    ∃ E : Fin (2+1) → ℂ → ℂ, (∀ i, Meromorphic (E i)) ∧
      (∀ i, ∀ t ∈ domain₂, HasSum (w.cuspTerm p ω i t) (E i t)) ∧
      let V := fun t i => standard p t * E i t
      let H := fun t => Gunji.completed p (PrimeTwo.X p t) 1 (epsilon p) (V t)
      (∀ i, Meromorphic (fun t => H t i)) ∧
      ∀ u : ℂ, ∀ᶠ t in 𝓝[≠] u,
        V (3/2-t) = Gunji.reflection p (PrimeTwo.X p t) (PrimeTwo.X p (3/2-t)) 1 (epsilon p) 2 *ᵥ V t ∧
        ∀ i, H (3/2-t) i = H t i.rev := by
  let C := coordinates h2 hω he
  refine ⟨fun i => C.E i w.lift,fun i => C.E_meromorphic i w.lift,
    fun i _ ht => w.quadratic_sum C i ht,fun i => C.characteristic_meromorphic i w.lift,?_⟩
  intro u
  exact (C.cusp_germ w.lift u).and (C.characteristic_germ w.lift u)

open PrimeTwo in
theorem classical_trivial_equation (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) :
    ∃ E : Fin (2+1) → ℂ → ℂ, (∀ i, Meromorphic (E i)) ∧
      (∀ i, ∀ t ∈ domain₂, HasSum (w.cuspTerm p 1 i t) (E i t)) ∧
      let V := fun t i => Flag.standardFactor t * E i t
      let H := fun t => Gunji.Trivial.completed p (PrimeTwo.X p t) (V t)
      (∀ i, Meromorphic (fun t => H t i)) ∧
      ∀ u : ℂ, ∀ᶠ t in 𝓝[≠] u,
        V (3/2-t) = Gunji.Trivial.reflection p (PrimeTwo.X p t) (PrimeTwo.X p (3/2-t)) 2 *ᵥ V t ∧
        ∀ i, H (3/2-t) i = H t i.rev := by
  refine ⟨fun i => continued p i w.lift,fun i => continued_meromorphic p i w.lift,
    fun i _ ht => w.trivial_sum h2 i ht,fun i => characteristic_meromorphic p i w.lift,?_⟩
  intro u
  filter_upwards [continued_germ p w.lift u,generic_germ p u,characteristic_germ p w.lift u]
    with t hc hg hh
  rw [reflection_eq_gunji p hg] at hc
  exact ⟨hc,hh⟩

end RamifiedSiegelSeries.Spherical.SiegelPoint
