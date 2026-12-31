module

public import RamifiedSiegelSeries.GlobalFlagContinuation
public import RamifiedSiegelSeries.GlobalPrimitive

/-! # Agreement with the absolutely convergent flag sum -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Complex EisensteinSeries
variable (g : Sp 2 ℝ) (w : Plane → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)
variable {s a b : ℂ}

/-- Ordinary flag coordinates. The squared length and squared covolume
are those of actual vectors and planes in the same moving lattice. -/
def flagTerm (a b : ℂ) (x : Plane × Elliptic.Coord) :=
  w x.1 * (vol g x.1:ℂ)^(-b) * (lengthSq g (embed (liftFrame x.1) x.2):ℂ)^(-a)

theorem term_eq (a b : ℂ) (v : Plane) (u : Elliptic.Coord) :
    baseTerm g w (b+a/2) v * Elliptic.term (shape g (liftFrame v)) a u =
      arch a * flagTerm g w a b (v,u) := by
  have hv := vol_pos g v
  have hne := ofReal_ne_zero.mpr hv.ne'
  rw [Elliptic.term,height_shape,ofReal_div,Complex.div_cpow_ofReal_nonneg
    (lengthSq_nonneg _ _) (Real.sqrt_nonneg _)]
  have he : ((Real.sqrt (vol g v):ℝ):ℂ)^a = (vol g v:ℂ)^(a/2) := by
    rw [Real.sqrt_eq_rpow,← Complex.cpow_mul_ofReal_nonneg hv.le]
    congr 1
    push_cast
    ring
  simp only [baseTerm,flagTerm,arch]
  change _ * (_ / (_ / ((Real.sqrt (vol g v):ℝ):ℂ)^a)) = _
  rw [he,neg_add,cpow_add _ _ hne,cpow_neg _ (a/2),cpow_neg (lengthSq g (embed (liftFrame v) u):ℂ) a]
  have hn : (vol g v:ℂ)^(a/2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
  rw [div_div_eq_mul_div]
  generalize (vol g v:ℂ)^(a/2) = z at *
  simp only [div_eq_mul_inv]
  field_simp

include hw

set_option maxHeartbeats 700000 in
theorem absolute_normalized (ha : 2 < a.re) (hs : 3/2+a.re/2 < s.re) :
    Summable (fun x : Plane × Elliptic.Coord =>
      baseTerm g w s x.1 * Elliptic.term (shape g (liftFrame x.1)) a x.2) := by
  have ht (v : Plane) := (Elliptic.completed_sum (shape g (liftFrame v))
    (show 1 < a.re by linarith)).summable
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨fun v => ((ht v).mul_left (baseTerm g w s v)).norm,?_⟩
  refine ((vol_summable g (show 3/2 < s.re - a.re/2 by linarith)).mul_right
    (‖arch a‖ * mass g a.re)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_
  intro v
  simp_rw [norm_mul,tsum_mul_left]
  refine (mul_le_mul (baseTerm_le g w hw s v) (shape_absolute g (liftFrame v) ha)
    (tsum_nonneg fun _ => norm_nonneg _) (Real.rpow_nonneg (vol_pos g v).le _)).trans ?_
  rw [show -(s.re-a.re/2) = -s.re + a.re/2 by ring,Real.rpow_add (vol_pos g v)]
  unfold vol
  exact le_of_eq (by ring)

theorem normalized_sum (ha : 2 < a.re) (hs : 3/2+a.re/2 < s.re) :
    HasSum (fun x : Plane × Elliptic.Coord =>
      baseTerm g w s x.1 * Elliptic.term (shape g (liftFrame x.1)) a x.2)
      (2 * completed g w s a) := by
  have H := absolute_normalized g w hw ha hs
  refine H.hasSum_iff.mpr ?_
  rw [H.tsum_prod]
  have ht : tube s a := by
    obtain ⟨m,hm,h⟩ := exists_between (show a.re < 2*(s.re-3/2) by linarith)
    exact ⟨m,ha.trans hm,by linarith,hm,by linarith⟩
  have hb := summable_base g w hw (tube_domain ht)
  have hp := summable_part g w hw ht
  have he (v : Plane) : (∑' u, baseTerm g w s v * Elliptic.term (shape g (liftFrame v)) a u)
      = part g w s a v - baseTerm g w s v / a - baseTerm g w s v / (1-a) := by
    rw [tsum_mul_left,(Elliptic.completed_sum _ (show 1 < a.re by linarith)).tsum_eq,
      Elliptic.completed_eq,part]
    ring
  simp_rw [he]
  rw [(hp.sub (hb.div_const _)).tsum_sub (hb.div_const _),hp.tsum_sub (hb.div_const _),
    tsum_div_const,tsum_div_const,completed,regular,base]
  ring

theorem flag_sum (ha : 2 < a.re) (hb : 3/2 < b.re) :
    HasSum (fun x => arch a * flagTerm g w a b x) (2 * completed g w (b+a/2) a) := by
  refine (normalized_sum g w hw ha (s := b+a/2) ?_).congr_fun fun x =>
    (term_eq g w a b x.1 x.2).symm
  rw [add_re,div_ofNat_re]
  linarith

abbrev Primitive := ↥(gammaSet 1 1 0)

theorem primitive_sum (ha : 2 < a.re) (hb : 3/2 < b.re) :
    HasSum (fun x : Plane × Primitive =>
      riemannZeta (2*a) * (arch a * flagTerm g w a b (x.1,x.2.val)))
        (2 * completed g w (b+a/2) a) := by
  let f : Plane × Primitive → Plane × Elliptic.Coord := fun x => (x.1,x.2.val)
  have hi : Function.Injective f := fun _ _ h => Prod.ext (congrArg (fun p : Plane × Elliptic.Coord => p.1) h)
    (Subtype.ext (congrArg Prod.snd h))
  have H := flag_sum g w hw ha hb
  have h := (H.summable.comp_injective hi).mul_left (riemannZeta (2*a))
  refine h.hasSum_iff.mpr ?_
  rw [h.tsum_prod,← H.tsum_eq,H.summable.tsum_prod]
  apply tsum_congr
  intro v
  simp only [Function.comp_apply,f,← term_eq,tsum_mul_left]
  rw [(Elliptic.completed_sum _ (show 1 < a.re by linarith)).tsum_eq,
    Elliptic.completed_primitive _ (by linarith)]
  simp only [Elliptic.primitiveSum,Pi.one_apply,one_mul]
  ring

end RamifiedSiegelSeries.Spherical.Flag
