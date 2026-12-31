module

public import RamifiedSiegelSeries.GunjiChannel
public import RamifiedSiegelSeries.GunjiRise

/-! # Pinning down the reflection from a single corner -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Matrix Finset

variable {n : ℕ} {q : ℝ} {X χ β u : ℂ}

variable {Y : ℂ}

private theorem backwards {P : Fin (n+1) → Prop} (he : P (Fin.last n))
    (hs : ∀ i j : Fin (n+1), i.val+1 = j.val → P j → P i) (i : Fin (n+1)) : P i := by
  by_cases hi : i.val = n
  · exact (show Fin.last n = i by ext; simp [hi]) ▸ he
  · exact hs i ⟨i.val+1,by omega⟩ rfl (backwards he hs _)
termination_by n - i.val
decreasing_by omega

/-- The second triangular recurrence is needed only at adjacent indices.
Its nonzero coefficient lies below the diagonal and is independent of X. -/
theorem channel_normalize (hq : 1 < q) (hb : β ≠ 0)
    (hu : u ≠ 0) (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (hs : Regular q X n)
    (hoff : ∀ i j : Fin (n+1), i.rev ≠ j → channel q X Y χ β u n i j = 0)
    (hc : ∀ i j : Fin (n+1), i.val+1 = j.val →
      rise q X χ β n i.val * channel q X Y χ β u n j j.rev =
      channel q X Y χ β u n i i.rev * (((q:ℂ)^n-(q:ℂ)^j.rev.val)/β))
    (hg : ∀ i : ℕ, i < n →
      rise q X χ β n i * (gamma q Y β (n-i-1) / gamma q X β (i+1)) =
        ((q:ℂ)^n-(q:ℂ)^(n-i-1))/β * (gamma q Y β (n-i) / gamma q X β i)) :
    channel q X Y χ β u n = gamma q X β n • reversal q Y X β n := by
  have hd (i : Fin (n+1)) : channel q X Y χ β u n i i.rev =
      gamma q X β n * (gamma q Y β i.rev.val / gamma q X β i.val) := by
    apply backwards (P := fun j ↦ channel q X Y χ β u n j j.rev =
      gamma q X β n * (gamma q Y β j.rev.val / gamma q X β j.val)) _ _ i
    · rw [Fin.rev_last,channel_corner hq hu hr,Fin.val_last,Fin.val_zero]
      have hn : gamma q X β n ≠ 0 := hs.gamma_ne hb (Fin.last n)
      rw [show gamma q Y β 0 = 1 by simp [gamma]]
      field_simp
    · intro l r hl ih
      have hi : l.val < n := by omega
      have he := hc l r hl
      have hx : ((q:ℂ)^n-(q:ℂ)^r.rev.val)/β ≠ 0 := by
        apply div_ne_zero _ hb
        apply sub_ne_zero.mpr
        have hx : r.rev.val < n := by rw [Fin.val_rev]; omega
        exact_mod_cast (pow_lt_pow_right₀ hq hx).ne'
      apply mul_right_cancel₀ hx
      rw [← he, ih,show r.rev.val = n-l.val-1 by rw [Fin.val_rev]; omega,
        show l.rev.val = n-l.val by rw [Fin.val_rev]; omega, ← hl]
      rw [mul_left_comm, hg _ hi]
      ring
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,reversal,Matrix.of_apply]
  split
  next h => subst j; exact hd i
  next h => rw [hoff i j h,mul_zero]

theorem raw_cusp_of_channel (hs : Simple q X n) (hs' : Simple q Y n)
    (hc : channel q X Y χ β u n = gamma q X β n • reversal q Y X β n) :
    (rawMatrix q u β n)ᵀ = gamma q X β n • reflection q Y X χ β n := by
  have he := congrArg (fun A ↦ C q X χ n * A * B q Y χ n) hc
  simp only [channel,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,C_mul_B χ hs,
    Matrix.one_mul] at he
  simpa only [reflection,Matrix.mul_assoc,C_mul_B χ hs',Matrix.mul_one] using he

theorem completed_of_channel {v w : CVec n} {g : ℂ}
    (hs : Regular q X n) (hb : β ≠ 0) (hs' : Simple q Y n)
    (hc : channel q X Y χ β u n = gamma q X β n • reversal q Y X β n)
    (hf : (rawMatrix q u β n)ᵀ *ᵥ v = g • w) (i : Fin (n+1)) :
    gamma q X β n * completed q Y χ β v i.rev = g * completed q X χ β w i := by
  have he := congrArg (fun A ↦ A *ᵥ (B q Y χ n *ᵥ v)) hc
  simp only [channel,← mulVec_mulVec,Matrix.smul_mulVec] at he
  rw [mulVec_mulVec v (C q Y χ n) (B q Y χ n), C_mul_B χ hs',one_mulVec,hf,mulVec_smul] at he
  have hi := congrFun he i
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,reversal_apply] at hi
  rw [completed,completed,mul_left_comm g,hi]
  have hn := hs.gamma_ne hb i
  field_simp

end RamifiedSiegelSeries.Gunji
