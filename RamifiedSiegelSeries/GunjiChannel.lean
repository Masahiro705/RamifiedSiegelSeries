module

public import RamifiedSiegelSeries.GunjiReflection
public import RamifiedSiegelSeries.GunjiUpReflection

/-! # The local matrix in the two triangular eigenbases -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Matrix Finset

variable {n : ℕ} {q : ℝ} {X χ β u : ℂ}

variable {Y : ℂ}

def channel (q : ℝ) (X Y χ β u : ℂ) (n : ℕ) :=
  B q X χ n * (rawMatrix q u β n)ᵀ * C q Y χ n

theorem channel_off (hq : 1 < q) (hb : β ≠ 0) (hβ : β^2 = χ / q)
    (hu : u ≠ 0) (hX : X^2 = (q:ℂ)^(n+1)*u) (hx : X ≠ 0) (hy : Y = (q:ℂ)^(n+1)/X)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n)
    (hden : ∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) k.val ≠ 0)
    (hs : Simple q X n) (i j : Fin (n+1)) (hne : i.rev ≠ j) :
    channel q X Y χ β u n i j = 0 := by
  have hp := good_of_real hq
  have hs' := simple_reflect hp.1 hx hy hs
  have hr' := raw_D_transfer hq hb hβ hu hX hr hden
  rw [← hy,show u⁻¹ = (q:ℂ)^(n+1)/X^2 by rw [hX]; have := hp.1; field_simp] at hr'
  have hl : Δ q Y n * (C q Y χ n)ᵀ = (C q Y χ n)ᵀ * (D q Y χ n)ᵀ := by
    simpa [Δ] using congrArg Matrix.transpose (D_mul_C χ hs').symm
  have hh : (D q X χ n)ᵀ * (B q X χ n)ᵀ = (B q X χ n)ᵀ * Δ q X n := by
    simpa [Δ] using congrArg Matrix.transpose (B_mul_D χ hs)
  have he := antidiagonal hp.1 hx hy hs (transport hl hr' hh) j i
    (fun h ↦ hne (by rw [← h,Fin.rev_rev]))
  change ((B q X χ n * (rawMatrix q u β n)ᵀ * C q Y χ n)ᵀ) j i = 0
  simpa only [transpose_mul,transpose_transpose,Matrix.mul_assoc] using he

theorem raw_corner (hq : 1 < q) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (β : ℂ) :
    rawMatrix q u β n 0 (Fin.last n) = 1 := by
  rw [rawMatrix_eq hq hu hr]
  simp only [fullM,fullBlock,Matrix.of_apply,Fin.val_zero,Fin.val_last,Nat.sub_self,
    Nat.add_zero,revWeight_zero,pow_zero,one_mul,Full.kernel,
    Nat.zero_mod,Nat.zero_div, Full.series]
  rw [sum_eq_single 0]
  · simp [Full.term,Full.tailFactor,headFactor,cPoch,Normalization.poch]
  · exact fun k _ hk ↦ Full.vanishL hq (Nat.pos_of_ne_zero hk) _ _ _ _
  · simp

theorem channel_corner (hq : 1 < q) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) (X Y χ β : ℂ) :
    channel q X Y χ β u n (Fin.last n) 0 = 1 := by
  rw [channel,Matrix.mul_apply,sum_eq_single 0]
  · rw [C_diag,mul_one,Matrix.mul_apply,sum_eq_single (Fin.last n)]
    · rw [B_diag,one_mul,transpose_apply,raw_corner hq hu hr]
    · intro i _ hi
      simp [B,tri,b,hi]
    · simp
  · intro i _ hi
    simp [C,tri,c,hi]
  · simp

theorem channel_commute (hs : Simple q X n) (hs' : Simple q Y n)
    (J : Square n) (hc : J * rawMatrix q u β n = rawMatrix q u β n * J) :
    (B q X χ n * Jᵀ * C q X χ n) * channel q X Y χ β u n =
      channel q X Y χ β u n * (B q Y χ n * Jᵀ * C q Y χ n) := by
  have he : Jᵀ * (rawMatrix q u β n)ᵀ = (rawMatrix q u β n)ᵀ * Jᵀ := by
    rw [← transpose_mul,← transpose_mul,hc]
  unfold channel
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (C q X χ n) (B q X χ n),C_mul_B χ hs,Matrix.mul_one,
    Matrix.mul_assoc _ (C q Y χ n) (B q Y χ n),C_mul_B χ hs',Matrix.mul_one,
    Matrix.mul_assoc _ Jᵀ,he,← Matrix.mul_assoc]

theorem channel_recurrence {L R F : Square n}
    (hc : L * F = F * R) (ho : ∀ i j : Fin (n+1), i.rev ≠ j → F i j = 0)
    (i j : Fin (n+1)) :
    L i j * F j j.rev = F i i.rev * R i.rev j.rev := by
  have he := congrArg (fun A : Square n ↦ A i j.rev) hc
  simp only [Matrix.mul_apply] at he
  rw [sum_eq_single j,sum_eq_single i.rev] at he
  · exact he
  · intro k _ hk; rw [ho i k (Ne.symm hk),zero_mul]
  · simp
  · intro k _ hk; rw [ho k j.rev (by intro h; apply hk; simpa using congrArg Fin.rev h),mul_zero]
  · simp

end RamifiedSiegelSeries.Gunji
