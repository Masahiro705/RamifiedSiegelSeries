module

public import RamifiedSiegelSeries.PadicGunji
public import RamifiedSiegelSeries.GunjiProduct

/-!
# A ramified factor in integral congruence densities

For the single integral lattice ⟨1,p⟩ ⊥ ⟨1,−1⟩^a and an arbitrary
integral quadratic polynomial C, count representations modulo m p^r.
When m is prime to p, the normalized count splits into the count modulo m
and a sum of Jacquet integrals. The depth bound depends only on C and p,
so stability is simultaneous in m and a.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.PadicModel
open Matrix Filter
open scoped Classical

variable {n : ℕ}

/-- The normalized representation count for the same integral data at every modulus. -/
def congruenceDensity (p : ℕ) (C : Matrix (Fin n) (Fin n) ℤ) (a N : ℕ) [NeZero N] : ℂ :=
  gunjiDensity (p : ZMod N) (C.map (Int.castRingHom (ZMod N))) a

theorem congruenceDensity_mul (p : ℕ) (C : Matrix (Fin n) (Fin n) ℤ) (a : ℕ)
    {m k : ℕ} [NeZero m] [NeZero k] (hc : m.Coprime k) :
    congruenceDensity p C a (m*k) =
      congruenceDensity p C a m * congruenceDensity p C a k := by
  unfold congruenceDensity
  rw [gunjiDensity_equiv (ZMod.chineseRemainder hc),gunjiDensity_prod,map_natCast]
  congr 2 <;> ext i j <;> simp

variable (p : ℕ) [Fact p.Prime]

/-- The quotient identification is constructed, including at depth zero. -/
def levelEquivZMod (r : ℕ) : Level (p : ℤ_[p]) r ≃+* ZMod (p^r) :=
  (Ideal.quotEquivOfEq (PadicInt.ker_toZModPow (p := p) r).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow r)))

theorem congruenceDensity_level (C : Matrix (Fin n) (Fin n) ℤ) (a r : ℕ) :
    letI : ∀ k, Fintype (Level (p : ℤ_[p]) k) := enumeration p
    congruenceDensity p C a (p^r) =
      gunjiDensity (residue (p : ℤ_[p]) r p)
        (reduceMatrix (p : ℤ_[p]) r (C.map (Int.castRingHom ℤ_[p]))) a := by
  let : ∀ k, Fintype (Level (p : ℤ_[p]) k) := enumeration p
  rw [gunjiDensity_equiv (levelEquivZMod p r),map_natCast,map_natCast,congruenceDensity]
  congr 1
  ext i j
  simp

/-- The large-depth formula holds for every auxiliary modulus m coprime to p simultaneously.
The other primes in m are allowed to divide the discriminant. -/
theorem congruenceDensity_siegel (h2 : p ≠ 2)
    {ψ : AddChar ℚ_[p] ℂ} {ω : ℚ_[p] → ℂ}
    (hψ : ConductorZero (p : ℤ_[p]) ψ) (hω : TameQuadratic (p : ℤ_[p]) ω)
    (hπ : ω (p : ℚ_[p]) = 1)
    {C : Matrix (Fin n) (Fin n) ℤ} {h r : ℕ}
    (hb : PolarBound (p : ℤ_[p]) h (C.map (Int.castRingHom ℤ_[p]))) (hr : h < r)
    (a m : ℕ) [NeZero m] (hc : m.Coprime p) :
    letI : ∀ k, Fintype (Level (p : ℤ_[p]) k) := enumeration p
    congruenceDensity p C a (m*p^r) = congruenceDensity p C a m *
      ∑ j : Fin (n+1), rankOneGauss hψ ω (-1)^(n-j.val) *
        uncenteredSeries (p : ℤ_[p]) (measure p n) ψ (C.map (Int.castRingHom ℤ_[p]))
          ω ((a+1 : ℕ) : ℂ) j := by
  let : ∀ k, Fintype (Level (p : ℤ_[p]) k) := enumeration p
  rw [congruenceDensity_mul p C a (hc.pow_right r),congruenceDensity_level]
  exact congrArg (congruenceDensity p C a m * ·) (gunjiDensity_siegel
    (haarLattice_measurable n (integer_open p)) (volume p n) PadicInt.irreducible_p
    (two_unit p h2) hψ hω hπ hb hr a)

/-- A single choice of characters works for every degree and every nondegenerate
integral Fourier index. The cut-off is uniform in the modulus away from p
and in the number of hyperbolic planes. -/
theorem congruenceDensity_eventually (h2 : p ≠ 2) :
    letI : ∀ k, Fintype (Level (p : ℤ_[p]) k) := enumeration p
    ∃ (ψ : AddChar ℚ_[p] ℂ) (ω : ℚ_[p] → ℂ) (hψ : ConductorZero (p : ℤ_[p]) ψ),
      TameQuadratic (p : ℤ_[p]) ω ∧ (∀ x, x ≠ 0 → ω x^2 = 1) ∧ ω (p : ℚ_[p]) = 1 ∧
      ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ), (C+Cᵀ).det ≠ 0 →
      ∀ᶠ r : ℕ in atTop, ∀ (a m : ℕ) [NeZero m], m.Coprime p →
        congruenceDensity p C a (m*p^r) = congruenceDensity p C a m *
          ∑ j : Fin (n+1), rankOneGauss hψ ω (-1)^(n-j.val) *
            uncenteredSeries (p : ℤ_[p]) (measure p n) ψ (C.map (Int.castRingHom ℤ_[p]))
              ω ((a+1 : ℕ) : ℂ) j := by
  let : ∀ k, Fintype (Level (p : ℤ_[p]) k) := enumeration p
  have hp := PadicInt.irreducible_p (p := p)
  obtain ⟨ψ,hψ⟩ := exists_conductorZero ℚ_[p] hp
  obtain ⟨ω,hω,hsq,hπ⟩ := exists_tameQuadratic ℚ_[p] hp (two_unit p h2)
  refine ⟨ψ,ω,hψ,hω,hsq,hπ,?_⟩
  intro n C hC
  let e := Int.castRingHom ℤ_[p]
  have hD : (C.map e + (C.map e)ᵀ).det ≠ 0 := by
    have he : e.mapMatrix (C+Cᵀ) = C.map e + (C.map e)ᵀ := by
      rw [map_add]
      rfl
    rw [← he, ← e.map_det]
    exact Int.cast_ne_zero.mpr hC
  obtain ⟨h,hb⟩ := exists_polarBound hp hD
  filter_upwards [eventually_gt_atTop h] with r hr
  intro a m hm hc
  exact congruenceDensity_siegel p h2 hψ hω hπ hb hr a m hc

end RamifiedSiegelSeries.Local.PadicModel
