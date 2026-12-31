module

public import RamifiedSiegelSeries.GlobalEisenstein
public import Mathlib.Data.ZMod.Basic

/-! # Prime-level stabilization by splitting off the rows with p dividing c -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Real Complex MeasureTheory Set Filter
open scoped UpperHalfPlane Topology
variable (p : ℕ) [NeZero p] (z : ℍ)

/-- Completed weight-zero series with the two simple poles cleared. -/
def entire (z : ℍ) (s : ℂ) := s * (1-s) * (thetaPair z).Λ₀ s - 1

theorem entire_diff : Differentiable ℂ (entire z) := by
  exact ((differentiable_id.mul ((differentiable_const _).sub differentiable_id)).mul
    (completed_entire z)).sub (differentiable_const _)

theorem entire_reflect (s : ℂ) : entire z (1-s) = entire z s := by
  have he : (thetaPair z).symm = thetaPair z := by
    unfold thetaPair WeakFEPair.symm
    congr 1
    simp
  have h := (thetaPair z).functional_equation₀ s
  rw [he] at h
  have h' : (thetaPair z).Λ₀ (1-s) = (thetaPair z).Λ₀ s := by simpa [thetaPair] using h
  rw [entire,entire,h']
  ring

theorem entire_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    entire z s = s*(1-s)*completed z s := by
  rw [entire,completed_eq]
  have h2 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp
  ring

def dilate : ℍ :=
  ⟨(p:ℂ)*(z:ℂ), by simpa using mul_pos (Nat.cast_pos.mpr (NeZero.pos p) : (0:ℝ) < p) z.im_pos⟩

def digit (b : ZMod p) : ℍ :=
  ⟨((z:ℂ)+b.val)/(p:ℂ), by
    have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    rw [← Complex.ofReal_natCast p,Complex.div_ofReal_im]
    rw [Complex.add_im,Complex.natCast_im,add_zero]
    exact div_pos z.im_pos hp⟩

def rowsAt (p : ℕ) : Set Coord := {v | (v 0 : ZMod p) = 0}

def scale (p : ℕ) (v : Coord) : rowsAt p :=
  ⟨![(p:ℤ)*v 0,v 1],by simp [rowsAt]⟩

theorem scale_bijective : Function.Bijective (scale p) := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  constructor
  · intro u v h
    have h0 : (p:ℤ)*u 0 = p*v 0 := congrArg (fun x : rowsAt p => x.val 0) h
    have h1 : u 1 = v 1 := congrArg (fun x : rowsAt p => x.val 1) h
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hp h0
    exact h1
  · intro v
    obtain ⟨d,hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp v.property
    refine ⟨![d,v.val 1],Subtype.ext ?_⟩
    ext i
    fin_cases i
    · exact hd.symm
    rfl

theorem height_scale (v : Coord) : height z (scale p v) = (p:ℝ)*height (dilate p z) v := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hy := z.im_pos
  simp [height,dilate,scale,mul_assoc]
  field_simp

def stabilized (s : ℂ) : ℂ := entire z s - (p:ℂ)^(-s)*entire (dilate p z) s

theorem stabilized_diff : Differentiable ℂ (stabilized p z) := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  exact (entire_diff z).sub ((differentiable_id.neg.const_cpow (.inl hp)).mul
    (entire_diff (dilate p z)))

theorem stabilized_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : ↥((rowsAt p)ᶜ) => s*(1-s)*term z s v.val) (stabilized p z s) := by
  have hs0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  let e := Equiv.ofBijective _ (scale_bijective p)
  have h0 : HasSum (fun v : rowsAt p => term z s v.val)
      ((p:ℂ)^(-s)*completed (dilate p z) s) := by
    apply e.hasSum_iff.mp
    apply ((completed_sum (dilate p z) hs).mul_left ((p:ℂ)^(-s))).congr_fun
    intro v
    change term z s (scale p v) = _
    rw [term,term,height_scale,ofReal_mul,ofReal_mul_cpow (by positivity),ofReal_natCast,cpow_neg (p:ℂ)]
    ring
  have h := completed_sum z hs
  have hh := h.summable.tsum_subtype_add_tsum_subtype_compl (rowsAt p)
  rw [h0.tsum_eq,h.tsum_eq] at hh
  have h1 := (h.summable.subtype (fun v => v ∈ (rowsAt p)ᶜ)).hasSum.mul_left (s*(1-s))
  rw [stabilized,entire_eq _ hs0 hs1,entire_eq _ hs0 hs1,← hh]
  rw [mul_add,mul_left_comm ((p:ℂ)^(-s)),add_sub_cancel_left]
  exact h1

end RamifiedSiegelSeries.Elliptic
