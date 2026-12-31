module

public import RamifiedSiegelSeries.GlobalLevel
public import Mathlib.Algebra.Field.ZMod

/-! # Reindexing the Eisenstein sum under the Hecke representatives -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Real Complex MeasureTheory Set Filter
open scoped UpperHalfPlane Topology

abbrev FreeRow (p : ℕ) := ↥((rowsAt p)ᶜ)
variable {p : ℕ} [Fact p.Prime]

def pushDigit (v : ZMod p × FreeRow p) : FreeRow p :=
  ⟨![v.2.val 0,v.2.val 0 * v.1.val + (p:ℤ)*v.2.val 1],v.2.property⟩

theorem pushDigit_bijective (p : ℕ) [Fact p.Prime] :
    Function.Bijective (pushDigit (p := p)) := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  constructor
  · rintro ⟨a,u⟩ ⟨b,v⟩ he
    have h0 := congrArg (fun w : FreeRow p => w.val 0) he
    change u.val 0 = v.val 0 at h0
    have h1 : u.val 0 * a.val + (p:ℤ)*u.val 1 = v.val 0 * b.val + (p:ℤ)*v.val 1 :=
      congrArg (fun w : FreeRow p => w.val 1) he
    rw [h0] at h1
    have h := congrArg (fun i : ℤ => (i : ZMod p)) h1
    push_cast at h
    simp only [ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero] at h
    have hv : (v.val 0 : ZMod p) ≠ 0 := v.property
    have hab := mul_left_cancel₀ hv h
    subst b
    have h2 := mul_left_cancel₀ hp (add_left_cancel h1)
    congr 1
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0
    exact h2
  · intro v
    have hv : (v.val 0 : ZMod p) ≠ 0 := v.property
    let b := (v.val 1 : ZMod p) / v.val 0
    have hd : (p:ℤ) ∣ v.val 1 - v.val 0 * b.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      unfold b
      rw [mul_div_cancel₀ _ hv,sub_self]
    obtain ⟨d,hd⟩ := hd
    refine ⟨(b,⟨![v.val 0,d],v.property⟩),Subtype.ext ?_⟩
    ext i
    fin_cases i
    · rfl
    exact (eq_add_of_sub_eq' hd).symm

theorem height_digit (z : ℍ) (b : ZMod p) (v : FreeRow p) :
    height z (pushDigit (b,v)).val = p * height (digit p z b) v.val := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hi : (digit p z b).im = z.im / p := by
    change (((z:ℂ) + b.val) / p).im = _
    rw [← ofReal_natCast p,div_ofReal_im,add_im,natCast_im,add_zero]
    rfl
  have he : (pushDigit (b,v)).val 0 * (z:ℂ) + (pushDigit (b,v)).val 1 =
      (p:ℂ) * (v.val 0 * (digit p z b : ℂ) + v.val 1) := by
    simp only [pushDigit,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      Int.cast_add,Int.cast_mul,Int.cast_natCast]
    change _ = (p:ℂ) * (v.val 0 * (((z:ℂ)+b.val)/p) + v.val 1)
    field_simp
    ring
  rw [height,height,hi,he,norm_mul,Complex.norm_natCast]
  have hy := z.im_pos
  field_simp

theorem digit_sum (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    ∑ b : ZMod p, stabilized p (digit p z b) s = (p:ℂ)^s * stabilized p z s := by
  let e := Equiv.ofBijective _ (pushDigit_bijective p)
  have h := e.hasSum_iff.mpr ((stabilized_sum p z hs).mul_left ((p:ℂ)^s))
  have hs' (b : ZMod p) := stabilized_sum p (digit p z b) hs
  apply HasSum.unique (hasSum_fintype _)
  refine h.prod_fiberwise (fun b => (hs' b).congr_fun ?_)
  intro v
  change (p:ℂ)^s * (s*(1-s)*term z s (pushDigit (b,v)).val) = _
  have hn : (p:ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (.inl (by exact_mod_cast (NeZero.ne p)))
  rw [term,term,height_digit,ofReal_mul,ofReal_mul_cpow (by positivity),ofReal_natCast]
  rw [mul_left_comm,← div_div,← mul_div_assoc ((p:ℂ)^s),mul_div_cancel₀ _ hn]

end RamifiedSiegelSeries.Elliptic
