module

public import RamifiedSiegelSeries.FlagQuadraticFactors
public import RamifiedSiegelSeries.FlagQuadraticGaussSign

/-!
# Removing the redundant completed Dirichlet factor

The Mellin residue contains Λ(χ, 2s−1) in addition to the usual two
global factors. Its own functional equation accounts for precisely one
power of the conductor raised to s.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.QuadraticTwo
open RamifiedSiegelSeries.Spherical.Flag Complex DirichletCharacter Elliptic Filter Topology

variable (p : ℕ) [Fact p.Prime]

theorem legendre_primitive (h2 : p ≠ 2) : IsPrimitive (legendreChar p) :=
  ((Nat.dvd_prime (Fact.out : p.Prime)).mp (conductor_dvd_level (legendreChar p))).resolve_left
    (mt eq_one_iff_conductor_eq_one.mpr (legendreChar_ne_one p h2))

def standard (s : ℂ) := q p s * completedLFunction (legendreChar p) (2*s) *
  completedRiemannZeta (4*s-2)

theorem standard_meromorphic (h2 : p ≠ 2) : Meromorphic (standard p) := by
  have hd := (q_diff p).mul
    ((differentiable_completedLFunction (legendreChar_ne_one p h2)).comp
      (differentiable_id.const_mul (2:ℂ)))
  intro s
  refine ((hd.analyticAt s).meromorphicAt).mul ?_
  have h : Differentiable ℂ (fun t : ℂ => 4*t-2) := by fun_prop
  have hc := MeromorphicAt.const (1:ℂ) s
  have hu := (h.analyticAt s).meromorphicAt
  simp_rw [completedRiemannZeta_eq]
  exact (((differentiable_completedZeta₀.comp h).analyticAt s).meromorphicAt.sub
    (hc.div hu)).sub (hc.div (hc.sub hu))

def auxiliary (s : ℂ) := q p (s-3/2) * W p (s-1) * d (2*s-3/2)

theorem normal_standard {s : ℂ} (hs : s ≠ 1/2) :
    normal p s = auxiliary p s * standard p s := by
  have hn : 4*s-2 ≠ 0 := by
    rw [show 4*s-2 = 4*(s-1/2) from by ring]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs)
  have hz : 1+2*(2*s-3/2) = 4*s-2 := by ring
  rw [normal,auxiliary,standard,Z_completed (by rwa [hz]),hz,W,W,
    show 1+2*(s-1/2) = 2*s by ring,show 2*s-3/2 = s-3/2+s by ring,q_add]
  ring_nf

theorem auxiliary_reflect (h2 : p ≠ 2) (s : ℂ) :
    auxiliary p (3/2-s) = rootNumber (legendreChar p) * auxiliary p s := by
  have he := (legendre_primitive p h2).completedLFunction_one_sub (1+2*(s-1))
  rw [(legendreChar_quadratic p).inv] at he
  rw [auxiliary,auxiliary,W,W,show 1+2*(3/2-s-1) = 1-(1+2*(s-1)) by ring,
    show 2*(3/2-s)-3/2 = -(2*s-3/2) by ring,d_neg,he,
    ← show q p (1+2*(s-1)-1/2) = (p:ℂ)^(1+2*(s-1)-1/2) from rfl,← mul_assoc,
    ← mul_assoc,← q_add,show 3/2-s-3/2+(1+2*(s-1)-1/2) = s-3/2 by ring]
  ring

theorem standard_cross_root (h2 : p ≠ 2) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, rootNumber (legendreChar p) * (normal p t * standard p (3/2-t)) =
      normal p (3/2-t) * standard p t := by
  have ha (a : ℂ) : ∀ᶠ t in 𝓝[≠] s, t ≠ a := by
    by_cases he : s = a
    · subst a; exact self_mem_nhdsWithin
    exact (eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds
  filter_upwards [ha 1,ha (1/2)] with t h₁ h₂
  have ht : 3/2-t ≠ 1/2 := by
    intro h
    apply h₁
    linear_combination -h
  rw [normal_standard p h₂,normal_standard p ht,auxiliary_reflect p h2]
  ring

theorem gauss_sign (he : Even (legendreChar p)) (h2 : p ≠ 2) :
    gaussFactor p = (p:ℂ)^(1/2:ℂ) := by
  have he' : (quadraticChar (ZMod p) (-1) : ℤ) = 1 := by
    have h : ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) = 1 := he
    exact_mod_cast h
  rw [quadraticChar_neg_one (by rwa [ZMod.ringChar_zmod_n]),ZMod.card,ZMod.χ₄_nat_eq_if_mod_four] at he'
  exact GaussLimit.gauss_positive p (p/4) h2 (by split_ifs at he' <;> omega)

theorem rootNumber_one (he : Even (legendreChar p)) (h2 : p ≠ 2) :
    rootNumber (legendreChar p) = 1 := by
  have hn : (p:ℂ)^(1/2:ℂ) ≠ 0 := q_ne p _
  rw [rootNumber,ite_eq_left he,pow_zero,div_one,← gaussFactor,gauss_sign p he h2,div_self hn]

theorem standard_cross (he : Even (legendreChar p)) (h2 : p ≠ 2) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, normal p t * standard p (3/2-t) =
      normal p (3/2-t) * standard p t := by
  simpa only [rootNumber_one p he h2,one_mul] using standard_cross_root p h2 s

end RamifiedSiegelSeries.Spherical.QuadraticTwo
