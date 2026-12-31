module

public import RamifiedSiegelSeries.TrivialMeromorphic
public import RamifiedSiegelSeries.GunjiSpecialization
public import RamifiedSiegelSeries.SiegelPolynomial

/-!
# The image index from two consecutive quadratic twists

Over the finite quotient the two lines with coefficients 1 and −1
form a hyperbolic plane. Comparing the Gaussian generator at successive
integral exponents therefore recovers the exact image size.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset
open scoped Classical

variable {n r : ℕ}

theorem hyperbolic_mean {R : Type*} [CommRing R] [Fintype R]
    (ht : IsUnit (2:R)) {φ : AddChar R ℂ} (hφ : Primitive φ) (S : Sym n R) :
    formMean φ S 1 * formMean φ S (-1) = 1 / (imageSize S.val : ℂ) := by
  let f : (Fin n → R) × (Fin n → R) → (Fin n → R) × (Fin n → R) :=
    fun x => (x.1-x.2,x.1+x.2)
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨v,w⟩ he
    have h := (Prod.mk.inj he)
    have hx : x = v := by
      funext i
      apply ht.mul_right_inj.mp
      rw [two_mul,two_mul]
      have h₁ := congrFun h.1 i
      have h₂ := congrFun h.2 i
      simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂
      linear_combination h₁ + h₂
    exact Prod.ext hx (add_left_cancel (by rw [← hx]; exact h.2.trans (by rw [hx])))
  have he : (∑ x : Fin n → R, φ (1 * quad S.val x)) *
      (∑ y : Fin n → R, φ (-1 * quad S.val y)) =
      ∑ t : (Fin n → R) × (Fin n → R), φ (t.1 ⬝ᵥ (S.val *ᵥ t.2)) := by
    rw [Fintype.sum_mul_sum,← Fintype.sum_prod_type']
    refine Fintype.sum_bijective f (Finite.injective_iff_bijective.mp hi) _ _ fun t => ?_
    dsimp only [f]
    rw [← AddChar.map_add_eq_mul,one_mul,neg_one_mul,mulVec_add,sub_dotProduct,
      dotProduct_add,dotProduct_add]
    have hs : t.1 ⬝ᵥ (S.val *ᵥ t.2) = t.2 ⬝ᵥ (S.val *ᵥ t.1) := by
      rw [dotProduct_mulVec,← mulVec_transpose,S.property.eq,dotProduct_comm]
    rw [hs]
    unfold quad
    congr 1
    abel
  have hn : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [formMean,formMean,div_mul_div_comm,he,hyperbolic_plane hφ,two_mul,pow_add]
  field_simp


variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} [∀ k, Fintype (Level π k)]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)

include hp in
omit [IsFractionRing O F] [∀ k, Fintype (Level π k)] in
theorem level_primitive (r : ℕ) : Primitive (hψ.level r) := by
  have hm : (Ideal.span {π}).IsMaximal := hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  cases r with
  | zero => exact fun x hx => (hx ((levelZero_subsingleton π).elim x 0)).elim
  | succ r => exact hψ.primitive hm r

include hp ht hψ

theorem denominator_image (S : Sym n (Level π r)) (j : Fin (n+1)) (k : ℕ) (u : Oˣ)
    (H : ∀ (χ : F → ℂ) (f : Block n F → ℂ), TameQuadratic π χ →
      RamifiedSection π 1 χ f → f (bigCell (fractionSym F π r (symRep π r S))) =
        χ (algebraMap O F (u : O)) * ((χ (algebraMap O F π))⁻¹)^k * weylValue O f j) :
    imageSize S.val = Nat.card (Level π 1)^k := by
  obtain ⟨ω,hω,_,hπ⟩ := exists_tameQuadratic F hp ht
  let g := rankOneGauss hψ ω (-1)
  let q : ℂ := Nat.card (Level π 1)
  let w := ω (algebraMap O F (u:O)) * g^(n-j.val)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hg : g ≠ 0 := by
    intro hg
    have hh := hω.gauss_sq hp hψ (b := -1) (isUnit_one.neg)
    exact (mul_ne_zero (hω.nonzero (neg_ne_zero.mpr one_ne_zero)) hq)
      (hh.symm.trans (show g^2 = 0 by rw [hg,zero_pow (by decide : 2 ≠ 0)]))
  have hw : w ≠ 0 := mul_ne_zero (hω.nonzero (u.isUnit.map (algebraMap O F)).ne_zero)
    (pow_ne_zero _ hg)
  have hG (a : ℕ) : gunjiWeight (hψ.level r) (residue π r π) a S =
      w * ((q⁻¹)^(a+1))^k := by
    let χ := centered π ω n (center n ((a+1 : ℕ) : ℂ))
    obtain ⟨hχ,hv,hu⟩ := gunji_twist hp hω hπ n a
    rw [gunji_weight hp ht hψ (χ := χ) hχ a hv,rankOneGauss_eq hp hψ hu,sectionWeight,
      H _ _ hχ (generator_ramified hp hχ _ n),hv,hu _ u.isUnit,weylValue,generator]
    simp only [fun t => (standardSection_tame hp hχ t).weyl_apply hp j,
      mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
    exact mul_right_comm _ _ _
  have h0 := hG 0
  have h1 := hG 1
  have ht' : IsUnit (2 : Level π r) := by simpa only [map_ofNat] using ht.map (residue π r)
  rw [gunjiWeight,pow_zero,mul_one] at h0
  rw [gunjiWeight,pow_one,h0,hyperbolic_mean ht' (level_primitive hp hψ r)] at h1
  have Hq : 1 / (imageSize S.val : ℂ) = ((q⁻¹)^k) := by
    apply mul_left_cancel₀ (mul_ne_zero hw (pow_ne_zero k (inv_ne_zero hq)))
    simpa only [zero_add,pow_one,show (1:ℕ)+1=2 from rfl,sq,mul_pow,← mul_assoc] using h1
  rw [one_div,inv_pow,_root_.inv_inj] at Hq
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_pow]
  exact Hq

end RamifiedSiegelSeries.Local.Trivial
