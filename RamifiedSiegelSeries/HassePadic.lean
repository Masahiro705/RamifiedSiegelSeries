module

public import RamifiedSiegelSeries.HasseHilbert
public import RamifiedSiegelSeries.HasseRecursion

/-!
# The Hasse coefficient directly in terms of p-adic conics and Legendre symbols

The discriminant unit is (−4)^(n/2) times the product of the diagonal
units. Its Legendre symbol and the conic signs below are independent of
the chosen lift of the ramified character to the fraction field.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse
open Local Local.PadicModel Insertion Finset Filter
open scoped Topology

variable {p n e : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

def legendre (x : ℤ_[p]) : ℂ := quadraticChar (ZMod p) (PadicInt.toZMod x)

private theorem red_eq {x y : ℤ_[p]} :
    red p x = red p y ↔ PadicInt.toZMod x = PadicInt.toZMod y := by
  rw [← sub_eq_zero,← map_sub,red_zero,← sub_eq_zero (a := PadicInt.toZMod x),
    ← map_sub,← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem legendre_eq (hω : TameQuadratic (p:ℤ_[p]) ω) {x : ℤ_[p]} (hx : IsUnit x) :
    legendre x = ω x := by
  have hn := (hx.map PadicInt.toZMod).ne_zero
  have hp : Irreducible (p:ℤ_[p]) := PadicInt.irreducible_p
  unfold legendre
  rcases quadraticChar_dichotomy hn with h|h
  · obtain ⟨y,hy⟩ := (quadraticChar_one_iff_isSquare hn).mp h
    obtain ⟨r,rfl⟩ := ZMod.ringHom_surjective PadicInt.toZMod y
    have he : red p x = red p (r*r) := red_eq.mpr (by rw [hy,map_mul])
    have hr : IsUnit r := by
      rw [map_mul] at he
      exact (red_unit _).mp (left_ne_zero_of_mul (he ▸ (red_unit _).mpr hx))
    have hc := congrArg (tameResidue (p:ℤ_[p]) ω) he
    unfold red at hc
    rw [map_mul,hω.residue_mul hp,hω.residue_apply hp hx,
      hω.residue_apply hp hr,← sq,hω.2.2.1 _ hr] at hc
    rw [h,Int.cast_one]
    exact hc.symm
  have he : ω x ≠ 1 := by
    intro he
    obtain ⟨y,_,hy⟩ := red_square hω hx he
    have hc : IsSquare (PadicInt.toZMod x) :=
      ⟨PadicInt.toZMod y, by rw [← map_mul]; exact red_eq.mp (by rw [map_mul,← sq,hy])⟩
    exact (quadraticChar_eq_neg_one_iff_not_one hn).mp h ((quadraticChar_one_iff_isSquare hn).mpr hc)
  rw [h,Int.cast_neg,Int.cast_one]
  exact ((sq_eq_one_iff.mp (hω.2.2.1 _ hx)).resolve_left he).symm

def discUnit (α : Fin n → ℤ_[p]) : ℤ_[p] := (-4)^(n/2) * ∏ i, α i

def conicInvariant (d : Fin n → ℚ_[p]) : ℂ :=
  ∏ i, ∏ j, if i ≤ j then conicSign (d i) (d j) else 1

def lines (A : Fin n → ℕ) (α : Fin n → ℤ_[p]) (i : Fin n) : ℚ_[p] :=
  (p:ℚ_[p])^(A i) * α i

def conicEta (A : Fin n → ℕ) (α : Fin n → ℤ_[p]) : ℂ :=
  let d := lines A α
  let D := ∏ i, d i
  legendre (discUnit α) * (conicInvariant d * conicSign D ((-1)^(n/2) * D))

def primitiveValue (A : Fin n → ℕ) (α : Fin n → ℤ_[p]) : ℂ :=
  if (∑ i, A i)%2 = 1 then legendre (-discUnit α) else 0

variable (h2 : p ≠ 2) (hω : TameQuadratic (p:ℤ_[p]) ω)
    {α : Fin n → ℤ_[p]} (hα : ∀ i, IsUnit (α i))

private def unitChar (hω : TameQuadratic (p:ℤ_[p]) ω) : ℤ_[p] →* ℂ where
  toFun x := ω x
  map_one' := by simpa using hω.one
  map_mul' x y := by simpa using hω.1 (x:ℚ_[p]) (y:ℚ_[p])

include h2 hα in
theorem discUnit_isUnit : IsUnit (discUnit α) := by
  have h4 : IsUnit (4:ℤ_[p]) := by convert (two_unit p h2).pow 2 using 1; norm_num
  exact (h4.neg.pow _).mul (IsUnit.prod_univ_iff.mpr hα)

include h2 hω hα
theorem discUnit_legendre :
    legendre (discUnit α) = unitDisc (ω (-1)) (fun i => ω (α i)) := by
  rw [legendre_eq hω (discUnit_isUnit h2 hα)]
  have h4 : unitChar hω (-4) = ω (-1) := by
    rw [show (-4:ℤ_[p]) = -1 * (2:ℤ_[p])^2 by norm_num,map_mul,map_pow]
    change ω ((-1:ℤ_[p]):ℚ_[p]) * ω ((2:ℤ_[p]):ℚ_[p])^2 = _
    rw [show ω ((2:ℤ_[p]):ℚ_[p])^2 = 1 from hω.2.2.1 _ (two_unit p h2)]
    simp
  change unitChar hω ((-4)^(n/2) * ∏ i, α i) = _
  rw [map_mul,map_pow,h4,map_prod]
  rfl

theorem primitiveValue_eq (A : Fin n → ℕ) :
    primitiveValue A α = starValue (ω (-1)) A (fun i => ω (α i)) := by
  rw [primitiveValue,starValue,← discUnit_legendre h2 hω hα]
  rw [legendre_eq hω (discUnit_isUnit h2 hα).neg,legendre_eq hω (discUnit_isUnit h2 hα),
    PadicInt.coe_neg,← neg_one_mul ((discUnit α):ℚ_[p]),hω.1]

theorem conicInvariant_eq (A : Fin n → ℕ) :
    conicInvariant (lines A α) = invariant (ω (-1)) A (fun i => ω (α i)) := by
  simp only [conicInvariant,lines,hilbert_conic h2 (hα _) (hα _) hω,invariant]

theorem conicEta_eq (A : Fin n → ℕ) :
    conicEta A α = eta (ω (-1)) A (fun i => ω (α i)) := by
  have hp : IsUnit (∏ i, α i) := IsUnit.prod_univ_iff.mpr hα
  have hq := ((isUnit_one (M := ℤ_[p])).neg.pow (n/2)).mul hp
  have hp' : ω ((∏ i, α i):ℤ_[p]) = ∏ i, ω (α i) := map_prod (unitChar hω) _ _
  have hq' : ω (((-1)^(n/2) * ∏ i, α i):ℤ_[p]) =
      unitDisc (ω (-1)) (fun i => ω (α i)) := by
    change unitChar hω _ = _
    rw [map_mul,map_pow,map_prod]
    unfold unitDisc
    rw [show unitChar hω (-1) = ω (-1) by change ω ((-1:ℤ_[p]):ℚ_[p]) = _; simp]
    rfl
  have hd : (∏ i, lines A α i) = (p:ℚ_[p])^(∑ i, A i) * ((∏ i, α i):ℤ_[p]) := by
    simp only [lines,prod_mul_distrib,prod_pow_eq_pow_sum,← PadicInt.algebraMap_apply, map_prod]
  have he : (-1:ℚ_[p])^(n/2) * (∏ i, lines A α i) =
      (p:ℚ_[p])^(∑ i, A i) * (((-1)^(n/2) * ∏ i, α i):ℤ_[p]) := by
    rw [hd]; push_cast; ring
  unfold conicEta
  dsimp only
  rw [discUnit_legendre h2 hω hα,conicInvariant_eq h2 hω hα A,he,hd,
    hilbert_conic h2 hp hq hω,hp',hq']
  rfl

end RamifiedSiegelSeries.Hasse
