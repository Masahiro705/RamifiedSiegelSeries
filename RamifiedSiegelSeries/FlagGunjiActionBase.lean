module

public import RamifiedSiegelSeries.GlobalPrimeGunji
public import RamifiedSiegelSeries.HassePadic
public import RamifiedSiegelSeries.GlobalCompareFricke

/-!
# Quadratic prime level: independence of the value assigned to p

The compact integral representatives see only the restriction to units.
This permits application of the classical Hecke and Fricke formulas to
every lift of the quadratic character, including non-unitary lifts.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open Matrix Local Local.PadicModel GlobalHecke PrimeTwo

variable {p : ℕ} [Fact p.Prime] {ω ψ : ℚ_[p] → ℂ}
    (hω : TameQuadratic (p:ℤ_[p]) ω) (h2 : p ≠ 2) (he : ω (-1) = 1)

include hω in
theorem quadratic_lift {n : ℕ} (hψ : TameQuadratic (p:ℤ_[p]) ψ) (i : Fin (n+1)) :
    levelSeries p ω i = levelSeries p ψ i := by
  ext g s
  rw [levelSeries_eq p _ _ _ hω,levelSeries_eq p _ _ _ hψ,
    cusp_parameter PadicInt.irreducible_p hω.unitParameter hω.2.1 hω.2.2.1 i
      hψ.unitParameter hψ.2.1 hψ.2.2.1
      (fun t ht => (Hasse.legendre_eq hω ht).symm.trans (Hasse.legendre_eq hψ ht))]

include hω h2 he in
theorem even_normalization :
    ∃ ψ : ℚ_[p] → ℂ, TameQuadratic (p:ℤ_[p]) ψ ∧ ψ (p:ℚ_[p]) = 1 ∧ ψ (-1) = 1 := by
  obtain ⟨χ,hχ,_,hπ⟩ := exists_tameQuadratic ℚ_[p] PadicInt.irreducible_p (two_unit p h2)
  refine ⟨χ,hχ,by simpa using hπ,?_⟩
  have he' := (Hasse.legendre_eq hχ (x := -1) isUnit_one.neg).symm.trans
    (Hasse.legendre_eq hω isUnit_one.neg)
  simpa [he] using he'

include hω h2 he in
theorem up_even (i : Fin (2+1)) (g : Sp 2 ℝ) {s : ℂ} (hs : s ∈ domain₂) :
    X p s * classicalUp p (fun x => levelSeries p ω i x s) g =
      ∑ j, Gunji.M p (X p s) 1 2 i j * levelSeries p ω j g s := by
  obtain ⟨χ,hχ,hπ,hχe⟩ := even_normalization hω h2 he
  simp only [quadratic_lift hω hχ]
  simpa only [X,hχe] using classicalUp_quadratic_two i g p hχ h2 hπ hs

include hω h2 he in
theorem fricke_even {n : ℕ} (i : Fin (n+1)) (g : Sp n ℝ) (s : ℂ) :
    levelSeries p ω i.rev (realFricke p g) s =
      (p:ℂ)^(n*s) * ((X p s)⁻¹ ^ i.val * levelSeries p ω i g s) := by
  obtain ⟨χ,hχ,hπ,hχe⟩ := even_normalization hω h2 he
  simp only [quadratic_lift hω hχ]
  simpa only [X,hχe,one_mul] using levelSeries_fricke p hχ h2 hπ i g s

theorem quadratic_M_diff (p : ℕ) [Fact p.Prime] (i j : Fin (2+1)) :
    Differentiable ℂ (fun s => Gunji.M p (X p s) 1 2 i j) := by
  simp only [Gunji.M_apply,Gunji.entry]
  split
  · exact (((((Differentiable.fun_pow (X_diff p) i.val).div_const _).mul_const _).mul_const
      _).mul_const _).div_const _
  exact differentiable_const _

end RamifiedSiegelSeries.Spherical.QuadraticTwo
