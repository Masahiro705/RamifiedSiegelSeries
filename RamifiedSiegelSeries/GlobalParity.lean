module

public import RamifiedSiegelSeries.GlobalHeckeSeries

/-!
# The two orientations in a spherical cusp sum

The weight of the opposite orientation differs by χ(−1).
The even case gives the ordinary parabolic sum. The odd case
vanishes for the spherical factor at infinity.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Local Complex

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {χ : F → ℂ} {s : ℂ}
    (hp : Irreducible π) (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)
    (i : Fin (n+1)) (g : Sp n ℝ)

include hp hm hn hq

theorem cusp_parameter {ψ : F → ℂ} (hm' : UnitParameter O ψ)
    (hn' : ∀ t : O, π ∣ t-1 → ψ (algebraMap O F t) = 1)
    (hq' : ∀ t : O, IsUnit t → (ψ (algebraMap O F t))^2 = 1)
    (heq : ∀ t : O, IsUnit t → χ (algebraMap O F t) = ψ (algebraMap O F t)) :
    cusp π χ i = cusp π ψ i := by
  have hh : finitePart (standardSection π χ i) = finitePart (standardSection π ψ i) :=
    funext fun v => weight_parameter hp hm hn hq hm' hn' hq' heq i (liftFrame v)
  funext x y
  unfold cusp globalize
  rw [hh]

theorem cusp_cosets (hpos : 0 < n) (hs : s ∈ domain n) :
    cusp π χ i g s = (1 + χ (-1))/2 *
      ∑' c : Coset n, weight π χ i c.out * (volSq c.out g : ℂ)^(-s) := by
  let f := fun v : oriented n => finitePart (standardSection π χ i) v * summand (metric g) s v.val
  let e := signedCosetEquiv hpos
  have hh : Summable (fun x => f (e x)) := (cusp_summable hp hm hn hq i g hs).comp_injective e.injective
  change _ * (∑' v, f v) = _
  rw [← e.tsum_eq f,hh.tsum_prod,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [tsum_fintype,Fintype.sum_bool]
  have en : (e (c,true)).val = -plucker c.out := rfl
  have ep : (e (c,false)).val = plucker c.out := rfl
  have hw : finitePart (standardSection π χ i) (e (c,true)) = χ (-1) * weight π χ i c.out :=
    weight_neg hp hm hn hq i ((liftFrame_spec _).trans en)
  have hw' : finitePart (standardSection π χ i) (e (c,false)) = weight π χ i c.out :=
    weight_eq hp hm hn hq i ((liftFrame_spec _).trans ep)
  have he (v : Vec n) : summand (metric g) s (-v) = summand (metric g) s v := by
    have he' : (fun j => ((-v) j : ℝ)) = -(fun j => (v j : ℝ)) := by ext; simp
    simp only [summand,height,he',mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  unfold f
  rw [hw,hw',en,ep,he,← metric_term g c.out]
  ring

theorem cusp_odd (hpos : 0 < n) (hs : s ∈ domain n) (hodd : χ (-1) = -1) :
    cusp π χ i g s = 0 := by simp [cusp_cosets hp hm hn hq i g hpos hs,hodd]

theorem cusp_even (hpos : 0 < n) (hs : s ∈ domain n) (heven : χ (-1) = 1) :
    cusp π χ i g s = ∑' c : Coset n, weight π χ i c.out * (volSq c.out g : ℂ)^(-s) := by
  rw [cusp_cosets hp hm hn hq i g hpos hs,heven,one_add_one_eq_two,div_self (by norm_num),one_mul]

end RamifiedSiegelSeries.Spherical
