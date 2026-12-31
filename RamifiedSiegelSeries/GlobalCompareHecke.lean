module

public import RamifiedSiegelSeries.GlobalCompareLocal
public import RamifiedSiegelSeries.GlobalPrimeLevel

/-!
# The classical real Hecke translates and the two Gunji matrices

For each representative [1 S; 0 p] of the global double coset, translate
the real symplectic argument by p^(-1/2) times this matrix. The normalized
finite-place action is p^(ns) times the average of the real translates.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Local Local.PadicModel GlobalHecke

variable {n p : ℕ} [Fact p.Prime]

def heckePair (S : Sym n (ZMod p)) : Comparison.Pair n p where
  front := representative S
  back := dual (representative S)
  fb := mul_dual_rep S
  bf := dual_rep_mul S
  front_sim := by
    simp [representative,J,fromBlocks_multiply,fromBlocks_transpose,fromBlocks_smul,
      (liftSym S).property.eq]
  back_sim := by
    rw [dual_rep]
    simp [J,fromBlocks_multiply,fromBlocks_transpose,fromBlocks_smul,
      (liftSym S).property.eq]
    rw [Nat.cast_comm,neg_add_cancel]
  pos := (Fact.out : p.Prime).pos

/-- Arithmetic mean over all symmetric residue matrices. -/
def classicalUp (p : ℕ) [Fact p.Prime] (f : Sp n ℝ → ℂ) (g : Sp n ℝ) : ℂ :=
  (∑ S : Sym n (ZMod p), f ((heckePair S).real * g)) / (p:ℂ)^(n*(n+1)/2)

variable {F O : Type*} [Field F] [CommRing O] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ} (g : Sp n ℝ) {s : ℂ}

theorem globalize_induced
    (hp : (p:F) ≠ 0) (hm : UnitParameter O χ) (hf : RamifiedSection π 1 χ f)
    (hχ : χ (p:F) = (p:ℂ)^(2*s))
    (hs : ∀ x : Sp n ℝ,
      Summable (fun v : oriented n => finitePart f v * summand (metric x) s v.val)) :
    globalize (induced p f) g s =
      (p:ℂ)^(n*s) * classicalUp p (fun x => globalize f x s) g := by
  have he (v : oriented n) :
      finitePart (induced p f) v * summand (metric g) s v.val =
        (∑ S : Sym n (ZMod p), finitePart ((heckePair S).translate f) v *
          summand (metric g) s v.val) / (p:ℂ)^(n*(n+1)/2) := by
    rw [finitePart,induced_sum,card_orbits,Nat.cast_pow,div_mul_eq_mul_div,Finset.sum_mul]
    rfl
  have hsum (S : Sym n (ZMod p)) (_ : S ∈ Finset.univ) :=
    (heckePair S).summable_translate hp hm hf g hχ (hs _)
  have he' : globalize (induced p f) g s =
      (∑ S : Sym n (ZMod p), globalize ((heckePair S).translate f) g s) /
        (p:ℂ)^(n*(n+1)/2) := by
    unfold globalize weighted
    simp_rw [he]
    rw [tsum_div_const,Summable.tsum_finsetSum hsum,← mul_div_assoc,Finset.mul_sum]
  rw [he']
  simp_rw [Comparison.Pair.globalize_translate _ hp hm hf g hχ]
  rw [classicalUp,← Finset.mul_sum,mul_div_assoc]

variable (p) (i : Fin (n+1)) (s) {ω : ℚ_[p] → ℂ}

theorem levelAction_eq_up (hω : TameQuadratic (p:ℤ_[p]) ω) (hπ : ω (p:ℚ_[p]) = 1)
    (hs : s ∈ domain n) :
    levelAction p ω i g s =
      (p:ℂ)^(n*s) * classicalUp p (fun x => levelSeries p ω i x s) g := by
  have hp := PadicInt.irreducible_p (p := p)
  have ht : TameQuadratic (p:ℤ_[p]) (centered (p:ℤ_[p]) ω n (center n (2*s))) :=
    hω.inducing_tame hp (inverseNorm_spec ℚ_[p] hp) _ _
  exact globalize_induced g (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    ht.unitParameter (sectionAt_standard hp hω _ i).1
    (by simpa using uniformizer_parameter p ω (by simpa using hπ) n (2*s))
    (fun x => cusp_summable hp ht.unitParameter ht.2.1 ht.2.2.1 i x hs)

theorem trivialAction_eq_up (hs : s ∈ domain n) :
    levelAction p 1 i g s =
      (p:ℂ)^(n*s) * classicalUp p (fun x => levelSeries p 1 i x s) g := by
  have hp := PadicInt.irreducible_p (p := p)
  let u := center n (2*s)
  have hm := Trivial.unitParameter ℚ_[p] hp n u
  have hn := Trivial.tame ℚ_[p] hp n u
  have hq (t : ℤ_[p]) (ha : IsUnit t) :
      centered (p:ℤ_[p]) (1:ℚ_[p] → ℂ) n u (algebraMap ℤ_[p] ℚ_[p] t)^2 = 1 := by
    rw [Trivial.unit hp _ _ ha,one_pow]
  exact globalize_induced g (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    hm (standardSection_standard hp.not_isUnit hm hn hq i).1
    (by simpa using uniformizer_parameter p 1 rfl n (2*s))
    (fun x => cusp_summable hp hm hn hq i x hs)

theorem classicalUp_quadratic (hω : TameQuadratic (p:ℤ_[p]) ω) (h2 : p ≠ 2)
    (hπ : ω (p:ℚ_[p]) = 1) (hs : s ∈ domain n) :
    (p:ℂ)^(n*s) * classicalUp p (fun x => levelSeries p ω i x s) g =
      ∑ t, Gunji.M p ((p:ℂ)^(2*s)) (ω (-1)) n i t * levelSeries p ω t g s := by
  rw [← levelAction_eq_up p g s i hω hπ hs,levelAction_quadratic p i g s hω h2 hπ hs]

theorem classicalUp_trivial (h2 : p ≠ 2) (hs : s ∈ domain n) :
    (p:ℂ)^(n*s) * classicalUp p (fun x => levelSeries p 1 i x s) g =
      ∑ t, Gunji.Trivial.M p ((p:ℂ)^(2*s)) n i t * levelSeries p 1 t g s := by
  rw [← trivialAction_eq_up p g s i hs,levelAction_trivial p i g s h2 hs]

end RamifiedSiegelSeries.Spherical
