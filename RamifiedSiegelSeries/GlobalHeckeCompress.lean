module

public import RamifiedSiegelSeries.GlobalHecke

/-! # Multiplicities of the upper-left block in the integral Hecke sum -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Matrix Local Finset

variable {n j p : ℕ} {R : Type*} [CommRing R]

def corner (h : j ≤ n) (S : Sym n R) : Sym j R :=
  ⟨S.val.submatrix (Fin.castLE h) (Fin.castLE h),
    IsSymm.ext fun _ _ => S.property.apply _ _⟩

def pad (n : ℕ) (T : Sym j R) : Sym n R :=
  ⟨Matrix.of fun i k =>
    if hi : i.val < j then if hk : k.val < j then T.val ⟨i.val,hi⟩ ⟨k.val,hk⟩ else 0 else 0,
    IsSymm.ext fun i k => by
      simp only [of_apply]
      split_ifs <;> first | rfl | exact T.property.apply _ _⟩

theorem corner_pad (h : j ≤ n) (T : Sym j R) : corner h (pad n T) = T := by
  apply Subtype.ext
  ext i k
  simp [corner,pad]

def translate (S : Sym n R) : Equiv.Perm (Sym n R) where
  toFun T := ⟨S.val + T.val,S.property.add T.property⟩
  invFun T := ⟨T.val - S.val,T.property.sub S.property⟩
  left_inv _ := Subtype.ext (add_sub_cancel_left _ _)
  right_inv _ := Subtype.ext (add_sub_cancel _ _)

theorem corner_translate (h : j ≤ n) (T : Sym j R) (S : Sym n R) :
    corner h (translate (pad n T) S) = translate (corner h S) T := by
  have he : (corner h (pad n T)).val = T.val := congrArg Subtype.val (corner_pad h T)
  apply Subtype.ext
  change (corner h (pad n T)).val + (corner h S).val = (corner h S).val + T.val
  rw [he,add_comm]

variable [NeZero p]

theorem sum_corner (h : j ≤ n) (f : Sym j (ZMod p) → ℂ) :
    (∑ S : Sym n (ZMod p), f (corner h S)) =
      (p:ℂ)^(n*(n+1)/2-j*(j+1)/2) * ∑ T, f T := by
  have he : (Fintype.card (Sym j (ZMod p)) : ℂ) * (∑ S : Sym n (ZMod p), f (corner h S)) =
      (Fintype.card (Sym n (ZMod p)) : ℂ) * ∑ T, f T := by
    calc
      _ = ∑ T : Sym j (ZMod p), ∑ S : Sym n (ZMod p), f (translate (corner h S) T) := by
        rw [← nsmul_eq_mul,← card_univ,← sum_const]
        refine sum_congr rfl fun T _ => ?_
        simp_rw [← corner_translate]
        exact (Equiv.sum_comp (translate (pad n T)) (f ∘ corner h)).symm
      _ = _ := by
        rw [sum_comm]
        simp only [Equiv.sum_comp,sum_const,card_univ,nsmul_eq_mul]
  rw [card_sym,card_sym,ZMod.card,Nat.cast_pow,Nat.cast_pow] at he
  have hn : j*(j+1)/2 ≤ n*(n+1)/2 := Nat.div_le_div_right
    (Nat.mul_le_mul h (Nat.succ_le_succ h))
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  apply mul_left_cancel₀ (pow_ne_zero (j*(j+1)/2) hp)
  rw [he,← mul_assoc,← pow_add,Nat.add_sub_of_le hn]

theorem average_corner (h : j ≤ n) (f : Sym j (ZMod p) → ℂ) :
    (∑ S : Sym n (ZMod p), f (corner h S)) / (p:ℂ)^(n*(n+1)/2) =
      (∑ T, f T) / (p:ℂ)^(j*(j+1)/2) := by
  have hn : j*(j+1)/2 ≤ n*(n+1)/2 := Nat.div_le_div_right
    (Nat.mul_le_mul h (Nat.succ_le_succ h))
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [sum_corner h f,pow_sub₀ _ hp hn]
  field_simp

end RamifiedSiegelSeries.GlobalHecke
