module

public import RamifiedSiegelSeries.GlobalPrimitiveFE
public import RamifiedSiegelSeries.GlobalMellinStrip

/-!
# Congruence conditions on the primitive rows of a binary form

The two ramified coefficients have the same Dirichlet factor. On the
untwisted side the rows with first coordinate divisible by p also receive
a contribution from *every* primitive row via the multiples of p.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Complex DirichletCharacter
open scoped UpperHalfPlane

variable (p : ℕ) [Fact p.Prime] (z : ℍ) (h2 : p ≠ 2) {s : ℂ}

def supportedRight (v : Coord) : ℂ :=
  if (v 0 : ZMod p) = 0 then legendre p (v 1) else 0

def cuspB' (s : ℂ) := (p:ℂ)^(-s) * cuspB p (legendre p) z s

def openCell (v : Coord) : ℂ := if (v 0 : ZMod p) = 0 then 0 else 1

def closedCell (s : ℂ) (v : Coord) : ℂ :=
  if (v 0 : ZMod p) = 0 then 1 else (p:ℂ)^(-2*s)

theorem cuspB'_diff (h : p ≠ 2) : Differentiable ℂ (cuspB' p z) :=
  (differentiable_id.neg.const_cpow (.inl (Nat.cast_ne_zero.mpr (NeZero.ne p)))).mul
    ((legendre_fourier p h).cuspB_diff z)

include h2 in
theorem cuspB'_reflection (s : ℂ) :
    gaussFactor p * cuspA p (legendre p) z (1-s) = (p:ℂ)^(2*s) * cuspB' p z s := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [ramified_reflection z p h2,cuspB',← mul_assoc,← cpow_add _ _ hp,
    show 2*s + -s = s by ring]

include h2 in
theorem cuspA_primitive (hs : 1 < s.re) :
    cuspA p (legendre p) z s = factor p s * primitiveSum z (leftTwist p (legendre p)) s := by
  rw [(legendre_fourier p h2).cuspA_eq z hs,leftTwist_primitive p _ z (legendre_mul p) hs,
    factor_eq p hs]

theorem supportedRight_bound (v : Coord) : ‖supportedRight p v‖ ≤ 1 := by
  unfold supportedRight
  split
  · exact twist_norm_le_one p _ (legendre_mul p) _
  simp

theorem supportedRight_scale (n : ℕ) (v : Coord) :
    supportedRight p (n • v) = legendre p n * supportedRight p v := by
  simp only [supportedRight,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,legendre_mul]
  by_cases hn : (n:ZMod p) = 0
  · simp [hn]
  simp [hn,mul_ite]

private theorem subset_twist {a : Coord → ℂ} (h : ∀ v ∉ rowsAt p, a v = 0)
    (b : Coord → ℂ) (hb : ∀ v, a (scale p v) = b v) (l : ℂ)
    (hs : HasSum (fun v => b v * term (dilate p z) s v) l) :
    HasSum (fun v => a v * term z s v) ((p:ℂ)^(-s)*l) := by
  rw [← hasSum_subtype_iff_of_support_subset (s := rowsAt p) (by
    intro v hv
    by_contra hn
    exact hv (by simp [h v hn]))]
  let e := Equiv.ofBijective _ (scale_bijective p)
  apply e.hasSum_iff.mp
  apply (hs.mul_left ((p:ℂ)^(-s))).congr_fun
  intro v
  change a (scale p v) * term z s (scale p v) = _
  rw [hb,term,term,height_scale,ofReal_mul,ofReal_mul_cpow (by positivity),ofReal_natCast,
    cpow_neg (p:ℂ)]
  ring

include h2 in
theorem cuspB'_sum (hs : 1 < s.re) :
    HasSum (fun v => supportedRight p v * term z s v) (cuspB' p z s) := by
  apply subset_twist p z _ _ _ _ ((legendre_fourier p h2).cuspB_sum z hs)
  · intro v hv
    exact ite_eq_right hv
  · intro v
    simp [supportedRight,rightTwist,scale]

include h2 in
theorem cuspB'_primitive (hs : 1 < s.re) :
    cuspB' p z s = factor p s * primitiveSum z (supportedRight p) s := by
  rw [← (cuspB'_sum p z h2 hs).tsum_eq,factor_eq p hs]
  exact gcd_factorization z _ _ (supportedRight_bound p) (supportedRight_scale p) hs

theorem openCell_trivial (v : Coord) :
    openCell p v = (1 : DirichletCharacter ℂ p) (v 0) := by
  by_cases he : (v 0 : ZMod p) = 0
  · simp [openCell,he,MulChar.map_zero]
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr he),openCell,ite_eq_right he]

theorem openCell_bound (v : Coord) : ‖openCell p v‖ ≤ 1 := by unfold openCell; split <;> simp

private theorem open_factor (hs : 1 < s.re) :
    twistedSum z (openCell p) s =
      ((1-(p:ℂ)^(-2*s))*riemannZeta (2*s)) * primitiveSum z (openCell p) s := by
  have ht : 1 < (2*s).re := by rw [two_mul,add_re]; linarith
  have he : 2*s ≠ 1 := by intro h; simp [h] at ht
  have hL := LFunctionTrivChar_eq_mul_riemannZeta (N := p) he
  rw [Nat.Prime.primeFactors (Fact.out : p.Prime),Finset.prod_singleton,← neg_mul] at hL
  rw [← hL,LFunctionTrivChar,LFunction_eq_LSeries _ ht]
  have hf := gcd_factorization z (openCell p) (fun n => (1 : DirichletCharacter ℂ p) n)
    (openCell_bound p) (by
      intro n v
      rw [openCell_trivial,openCell_trivial,Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,
        Int.cast_natCast,map_mul]) hs
  rw [hf,LSeries]
  congr 1
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn,MulChar.map_zero]
  rw [LSeries.term_of_ne_zero hn]

theorem dilate_primitive (hs : 1 < s.re) :
    (p:ℂ)^(-s) * completed (dilate p z) s =
      riemannZeta (2*s) * primitiveSum z (closedCell p s) s := by
  have h := (completed_sum z hs).sub (sum_twist z hs (openCell_bound p))
  have h' := subset_twist p z (a := fun v => 1 - openCell p v)
    (fun v hv => by simp [openCell,show (v 0 : ZMod p) ≠ 0 from hv])
    1 (fun v => by simp [openCell,scale]) _ (by simpa using completed_sum (dilate p z) hs)
  have he := h.unique (h'.congr_fun (fun v => by simp [sub_mul]))
  rw [open_factor p z hs,completed_primitive z hs] at he
  have e : primitiveSum z (closedCell p s) s = primitiveSum z 1 s -
      (1-(p:ℂ)^(-2*s)) * primitiveSum z (openCell p) s := by
    have ha := (sum_twist z hs (a := 1) (by simp)).summable.subtype
      (fun v => v ∈ EisensteinSeries.gammaSet 1 1 0)
    have hb := (sum_twist z hs (openCell_bound p)).summable.subtype
      (fun v => v ∈ EisensteinSeries.gammaSet 1 1 0)
    unfold primitiveSum
    rw [← tsum_mul_left]
    refine Eq.trans ?_ (ha.tsum_sub (hb.mul_left (1-(p:ℂ)^(-2*s))))
    apply tsum_congr
    intro v
    simp only [Function.comp_apply,closedCell,openCell,Pi.one_apply]
    split <;> ring
  rw [← he,e]
  ring

end RamifiedSiegelSeries.Elliptic
