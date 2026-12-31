module

public import RamifiedSiegelSeries.GlobalSiegelOperator

/-!
# The integral U(p) operator on the three continued degree-two cusp sums

Here r may be any system of representatives of the left cosets in
the double coset. The slash definition is used at Z, with weight zero.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix Local Filter Topology
variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}
open QuadraticTwo

variable (z : SiegelPoint 2) (r : GlobalHecke.Orbits p 2 → Block 2 ℤ)
    (hr : ∀ o, r o ∈ o.val) (i : Fin 3)
    (C : Coordinates p ω) (h2 : p ≠ 2)

include hr in
theorem hecke_quadratic_initial (hω : TameQuadratic (p:ℤ_[p]) ω)
    (hp : p ≠ 2) (he : ω (-1) = 1) {t : ℂ} (ht : t ∈ domain₂) :
    PrimeTwo.X p t * hecke r (Elliptic.legendreChar p).toMonoidHom z
      (fun g => levelSeries p ω i g t) =
      ∑ j, Gunji.M p (PrimeTwo.X p t) 1 2 i j * levelSeries p ω j z.lift t := by
  rw [hecke_eq r hr _ z (.inl hω) (matches_quadratic hω)]
  exact up_even hω hp he i z.lift ht

include hr in
theorem hecke_quadratic (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, PrimeTwo.X p t *
      hecke r (Elliptic.legendreChar p).toMonoidHom z (fun g => C.E i g t) =
        ∑ j, Gunji.M p (PrimeTwo.X p t) 1 2 i j * C.E j z.lift t := by
  filter_upwards [hecke_germ r hr _ z (.inl C.tame) (matches_quadratic C.tame)
    (C.E_meromorphic i) i (fun g _ => C.E_eq i g) s,C.continued_up i z.lift s] with t ha hb
  rw [ha,hb]

include hr h2 in
theorem hecke_trivial_initial {t : ℂ} (ht : t ∈ domain₂) :
    PrimeTwo.X p t * hecke r 1 z (fun g => levelSeries p 1 i g t) =
      ∑ j, Gunji.Trivial.M p (PrimeTwo.X p t) 2 i j * levelSeries p 1 j z.lift t := by
  rw [hecke_eq r hr _ z (.trivial p) (matches_one p)]
  exact classicalUp_trivial_two i z.lift p h2 ht

include hr h2 in
theorem hecke_trivial (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, PrimeTwo.X p t *
      hecke r 1 z (fun g => PrimeTwo.continued p i g t) =
        ∑ j, Gunji.Trivial.M p (PrimeTwo.X p t) 2 i j * PrimeTwo.continued p j z.lift t := by
  filter_upwards [hecke_germ r hr _ z (.trivial p) (matches_one p)
    (PrimeTwo.continued_meromorphic p i) i (fun g _ => PrimeTwo.continued_eq p h2 i g) s,
    PrimeTwo.continued_up p h2 i z.lift s] with t ha hb
  rw [ha,hb]

theorem quadratic_automorphy (s : ℂ) {γ : Sp 2 ℤ} (hγ : GlobalHecke.Gamma p γ.val) :
    ∀ᶠ t in 𝓝[≠] s, onDomain (fun g => C.E i g t) (GlobalHecke.action γ.val z.Z) =
      Elliptic.legendre p γ.val.toBlocks₂₂.det * C.E i z.lift t := by
  have h : Meromorphic (fun t => onDomain (fun g => C.E i g t)
      (GlobalHecke.action γ.val z.Z)) := onDomain_meromorphic (C.E_meromorphic i) _
  refine degree_two_unique h ((Meromorphic.const _).fun_mul (C.E_meromorphic i z.lift)) ?_ s
  intro t ht
  have ha := level_automorphic (.inl C.tame) (matches_quadratic C.tame) i z t γ.val hγ
  rw [neg_zero,zpow_zero,one_mul,onDomain_Z] at ha
  simp only [C.E_eq _ _ ht]
  exact ha

include h2 in
theorem trivial_automorphy (s : ℂ) {γ : Sp 2 ℤ} (hγ : GlobalHecke.Gamma p γ.val) :
    ∀ᶠ t in 𝓝[≠] s, onDomain (fun g => PrimeTwo.continued p i g t)
        (GlobalHecke.action γ.val z.Z) = PrimeTwo.continued p i z.lift t := by
  have h := onDomain_meromorphic (PrimeTwo.continued_meromorphic p i)
    (GlobalHecke.action γ.val z.Z)
  refine degree_two_unique h (PrimeTwo.continued_meromorphic p i z.lift) ?_ s
  intro t ht
  have ha := level_automorphic (.trivial p) (matches_one p) i z t γ.val hγ
  simpa [PrimeTwo.continued_eq p h2 _ _ ht,onDomain_Z] using ha

end RamifiedSiegelSeries.Spherical.SiegelPoint
