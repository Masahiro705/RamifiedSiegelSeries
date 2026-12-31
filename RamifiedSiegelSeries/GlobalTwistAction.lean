module

public import RamifiedSiegelSeries.GlobalTwist
public import RamifiedSiegelSeries.GlobalModular

/-!
# Automorphy and the digit averages of the two twisted row sums

On the first coordinate the digit action is bijective on rows with
nonzero residue. On the second coordinate, averaging the translation
annihilates exactly those rows by character orthogonality.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open UpperHalfPlane Matrix CongruenceSubgroup Finset Complex
open scoped MatrixGroups

variable (p : ℕ) [Fact p.Prime] (χ : ZMod p → ℂ) (z : ℍ)
    (hm : ∀ x y, χ (x*y) = χ x * χ y) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 p)

private theorem diag_prod (hγ : γ ∈ Gamma0 p) :
    (γ 0 0 : ZMod p) * (γ 1 1 : ZMod p) = 1 := by
  have h := γ.property
  rw [det_fin_two] at h
  have e := congrArg (fun a : ℤ => (a : ZMod p)) h
  push_cast at e
  simpa only [Gamma0_mem.mp hγ,mul_zero,sub_zero] using e

include hm hγ

theorem leftTwist_smul (s : ℂ) :
    twistedSum (γ • z) (leftTwist p χ) s =
      χ (γ 1 1) * twistedSum z (leftTwist p χ) s := by
  rw [twistedSum,twistedSum,← (rowEquiv γ).tsum_eq (fun v => leftTwist p χ v * term z s v),← tsum_mul_left]
  refine tsum_congr (fun v => ?_)
  change χ (v 0) * term (γ • z) s v =
    χ (γ 1 1) * (χ ((v ᵥ* γ) (0 : Fin 2)) * term z s (v ᵥ* γ))
  rw [term,term,height_smul,← mul_assoc,← hm]
  congr 2
  simp only [vecMul,dotProduct,Fin.sum_univ_two,Int.cast_add,Int.cast_mul,
    Gamma0_mem.mp hγ,mul_zero,add_zero]
  rw [mul_left_comm,mul_comm (γ 1 1 : ZMod p),diag_prod p hγ,mul_one]

theorem rightTwist_smul (s : ℂ) :
    twistedSum (dilate p (γ • z)) (rightTwist p χ) s =
      χ (γ 0 0) * twistedSum (dilate p z) (rightTwist p χ) s := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (Gamma0_mem.mp hγ)
  let δ : SL(2, ℤ) :=
    ⟨!![γ 0 0,(p:ℤ)*γ 0 1;c,γ 1 1],by
      have hg := γ.property
      rw [det_fin_two,hc] at hg
      simp only [det_fin_two,of_apply,cons_val_zero,cons_val_one]
      convert hg using 1
      ring⟩
  have hd : dilate p (γ • z) = δ • dilate p z := by
    apply UpperHalfPlane.ext
    change (p:ℂ) * ↑(γ • z) = _
    rw [coe_specialLinearGroup_apply,coe_specialLinearGroup_apply,hc]
    simp [δ,dilate]
    ring
  rw [hd,twistedSum,twistedSum,← (rowEquiv δ).tsum_eq (fun v => rightTwist p χ v * term (dilate p z) s v),← tsum_mul_left]
  refine tsum_congr (fun v => ?_)
  change χ (v 1) * term (δ • dilate p z) s v =
    χ (γ 0 0) * (χ ((v ᵥ* δ) (1 : Fin 2)) * term (dilate p z) s (v ᵥ* δ))
  rw [term,term,height_smul,← mul_assoc,← hm]
  congr 2
  simp only [vecMul,dotProduct,Fin.sum_univ_two,δ,of_apply,cons_val_zero,
    cons_val_one,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
    zero_mul,mul_zero,zero_add]
  rw [mul_left_comm,diag_prod p hγ,mul_one]

omit hm hγ

variable {s : ℂ} (hχ : ∀ x, ‖χ x‖ ≤ 1) (h0 : χ 0 = 0) (hz : ∑ x, χ x = 0)
    (hs : 1 < s.re)

include hs in
theorem sum_twist {a : Coord → ℂ} (ha : ∀ v, ‖a v‖ ≤ 1) :
    HasSum (fun v => a v * term z s v) (twistedSum z a s) := by
  have h := (completed_sum z hs).summable.norm
  refine (h.of_norm_bounded (f := fun v => a v * term z s v) ?_).hasSum
  intro v
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha v)

include hχ h0 hs in
theorem leftTwist_rows :
    HasSum (fun v : FreeRow p => χ (v.val 0) * term z s v.val)
      (twistedSum z (leftTwist p χ) s) := by
  have h := sum_twist z hs (a := leftTwist p χ) (fun v => hχ _)
  have hh := h.summable.tsum_subtype_add_tsum_subtype_compl (rowsAt p)
  have hzero : (∑' v : rowsAt p, leftTwist p χ v.val * term z s v.val) = 0 := by
    refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans (tsum_zero)
    intro v
    rw [leftTwist,show (v.val 0 : ZMod p) = 0 from v.property,h0,zero_mul]
  rw [hzero,zero_add,h.tsum_eq] at hh
  rw [← hh]
  exact (h.summable.subtype (fun v => v ∈ (rowsAt p)ᶜ)).hasSum

include hχ h0 hs in
theorem up_leftTwist :
    up p (fun w => twistedSum w (leftTwist p χ) s) z =
      (p:ℂ)^(s-1) * twistedSum z (leftTwist p χ) s := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [up,cpow_sub _ _ hp,cpow_one,div_mul_eq_mul_div]
  congr 1
  let e := Equiv.ofBijective _ (pushDigit_bijective p)
  have h := e.hasSum_iff.mpr ((leftTwist_rows p χ z hχ h0 hs).mul_left ((p:ℂ)^s))
  apply HasSum.unique (hasSum_fintype _)
  refine h.prod_fiberwise fun b => (leftTwist_rows p χ (digit p z b) hχ h0 hs).congr_fun ?_
  intro v
  change (p:ℂ)^s * (χ (v.val 0) * term z s (pushDigit (b,v)).val) = _
  have hn := Complex.cpow_ne_zero_iff (x := (p:ℂ)) (y := s) |>.mpr (.inl hp)
  rw [term,term,height_digit,ofReal_mul,ofReal_mul_cpow (by positivity),ofReal_natCast]
  rw [mul_left_comm,← div_div,← mul_div_assoc ((p:ℂ)^s),mul_div_cancel₀ _ hn]

private def translateBack (b : ZMod p) : Coord ≃ Coord where
  toFun v := ![v 0,v 1 - v 0 * b.val]
  invFun v := ![v 0,v 1 + v 0 * b.val]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

private theorem back_height (b : ZMod p) (v : Coord) :
    height (dilate p (digit p z b)) (translateBack p b v) = height z v := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have he : (dilate p (digit p z b) : ℂ) = (z:ℂ) + b.val := mul_div_cancel₀ _ hp
  have hi : (dilate p (digit p z b)).im = z.im := by
    change (dilate p (digit p z b) : ℂ).im = _
    rw [he,add_im,natCast_im,add_zero]
    rfl
  rw [height,height,hi,he]
  simp only [translateBack,Equiv.coe_fn_mk,cons_val_zero,cons_val_one,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  ring_nf

include hχ hs in
private theorem right_digit_rows (b : ZMod p) :
    HasSum (fun v : Coord => χ ((v 1 : ZMod p) - (v 0 : ZMod p)*b) * term z s v)
      (twistedSum (dilate p (digit p z b)) (rightTwist p χ) s) := by
  have h := sum_twist (dilate p (digit p z b)) hs (a := rightTwist p χ) (fun _ => hχ _)
  refine ((translateBack p b).hasSum_iff.mpr h).congr_fun fun v => ?_
  rw [Function.comp_apply,term,term,back_height]
  simp [rightTwist,translateBack]

include hz in
private theorem right_cancel (v : Coord) (hv : (v 0 : ZMod p) ≠ 0) :
    (∑ b : ZMod p, χ ((v 1 : ZMod p) - (v 0 : ZMod p)*b)) = 0 := by
  have hi : Function.Injective (fun b : ZMod p => (v 1 : ZMod p) - (v 0 : ZMod p)*b) :=
    fun _ _ h => mul_left_cancel₀ hv (sub_right_injective h)
  exact (Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hi)
    _ χ (fun _ => rfl)).trans hz

include hχ hz hs in
theorem up_rightTwist :
    up p (fun w => twistedSum (dilate p w) (rightTwist p χ) s) z =
      (p:ℂ)^(-s) * twistedSum (dilate p z) (rightTwist p χ) s := by
  let g := fun (b : ZMod p) (v : Coord) =>
    χ ((v 1 : ZMod p) - (v 0 : ZMod p)*b) * term z s v
  let f := fun v : Coord => ∑ b, g b v
  have h : HasSum f (∑ b, twistedSum (dilate p (digit p z b)) (rightTwist p χ) s) :=
    hasSum_sum (f := g) (fun b _ => right_digit_rows p χ z hχ hs b)
  have hsup : Function.support f ⊆ rowsAt p := by
    intro v hv
    by_contra hn
    apply hv
    unfold f g
    rw [← Finset.sum_mul,right_cancel p χ hz v hn,zero_mul]
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let e := Equiv.ofBijective _ (scale_bijective p)
  rw [up,← h.tsum_eq,← tsum_subtype_eq_of_support_subset hsup,← e.tsum_eq,
    twistedSum,← tsum_mul_left,← tsum_div_const]
  refine tsum_congr (fun v => ?_)
  change f (scale p v).val / (p:ℂ) = _
  unfold f g
  rw [← Finset.sum_mul,term,height_scale,ofReal_mul,ofReal_mul_cpow (by positivity),
    ofReal_natCast]
  simp only [scale,cons_val_zero,cons_val_one,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
    zero_mul,sub_zero,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [mul_assoc, mul_div_cancel_left₀ _ hp,rightTwist,term,cpow_neg (p:ℂ)]
  ring

end RamifiedSiegelSeries.Elliptic
