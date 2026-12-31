module

public import RamifiedSiegelSeries.GunjiPartition

/-!
# Descent from three consecutive levels of a fixed parity

Apply the completed reflection at e, e+2 and e+4. The increments of the
zeroth channel at reflected arguments have mutually inverse ratios.
Since the product of the two values is constant, each value itself is
geometric. The remaining channels then descend by reflection in degree
one less. This argument avoids a separate evaluation of the local root
number or of the determinant integral.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji

variable {m : ℕ}

theorem three_levels {a b c d w : ℂ} (hw : w + 1 ≠ 0) (hc : c ≠ 0)
    (ha : (a+c)*(b+d) = a*b) (hb : (a+c+w*c)*(w*(b+d)+d) = w*(a*b)) :
    w*(b+d) = b := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero hw hc)
  rw [mul_zero]
  linear_combination hb - (w+1)*ha

/-- The last value is the completion factor. -/
def Reflected {n : ℕ} (A B : CVec n) : Prop :=
  A (Fin.last n) ≠ 0 ∧ B (Fin.last n) ≠ 0 ∧ B 0 ≠ 0 ∧
    ∀ i, A (Fin.last n) * B i.rev = B 0 * A i

variable {n : ℕ} {A B C D E F : CVec n} {w : ℂ}

theorem Reflected.prod (h : Reflected A B) :
    A 0 * B 0 = A (Fin.last n) * B (Fin.last n) := by
  simpa only [Fin.rev_zero,mul_comm (B 0)] using (h.2.2.2 0).symm

theorem Reflected.first (h : Reflected A B) : A 0 ≠ 0 := by
  intro ha
  exact mul_ne_zero h.1 h.2.1 (by rw [← h.prod,ha,zero_mul])

theorem zeroth_scaling (h : Reflected A B) (h' : Reflected C D) (h'' : Reflected E F)
    (hc : C (Fin.last n) = A (Fin.last n)) (hd : D (Fin.last n) = B (Fin.last n))
    (he : E (Fin.last n) = A (Fin.last n)) (hf : F (Fin.last n) = B (Fin.last n))
    (hw : w+1 ≠ 0) (hne : C 0 - A 0 ≠ 0)
    (hi : E 0 - C 0 = w * (C 0 - A 0)) (hj : w * (F 0 - D 0) = D 0 - B 0) :
    w * D 0 = B 0 ∧ C 0 = w * A 0 := by
  have h1 := h'.prod
  have h2 := h''.prod
  rw [hc,hd,← h.prod] at h1
  rw [he,hf,← h.prod] at h2
  have hs : w * D 0 = B 0 := by
    have hh := three_levels (a := A 0) (b := B 0) (d := D 0 - B 0) hw hne
      (by rw [add_sub_cancel,add_sub_cancel,h1])
      (by rw [add_sub_cancel,add_sub_cancel,← hi,add_sub_cancel,← hj,← mul_add,
        add_sub_cancel,mul_left_comm,h2])
    rwa [add_sub_cancel] at hh
  exact ⟨hs,mul_right_cancel₀ h'.2.2.1 (by rw [h1,mul_assoc,mul_left_comm,hs])⟩

/-- A reflected difference supported on the first m+1 entries
becomes a shifted copy of the lower-degree vector. -/
theorem reflected_descent {U V U' V' : CVec (m+1)} {L R : CVec m} {d : ℂ}
    (h : Reflected U V) (h' : Reflected U' V') (hl : Reflected L R)
    (ht : U' (Fin.last (m+1)) = U (Fin.last (m+1)))
    (hs : w * V' 0 = V 0) (hd : ∀ i : Fin (m+1), V' i.castSucc - V i.castSucc = d * R i)
    (i : Fin (m+1)) :
    (U' i.succ - w * U i.succ) * L (Fin.last m) =
      (1-w) * U (Fin.last (m+1)) * L i := by
  let g := U (Fin.last (m+1))
  have hsub (j : Fin (m+1)) :
      V' 0 * (U' j.succ - w * U j.succ) = g * (d * R j.rev) := by
    have he := h'.2.2.2 j.succ
    rw [ht] at he
    rw [mul_sub,← he,mul_left_comm (V' 0),← mul_assoc w,hs,← h.2.2.2,
      ← mul_sub, Fin.rev_succ,hd]
  have he := hsub (Fin.last m)
  rw [Fin.succ_last,Fin.rev_last,ht,show ∀ x : ℂ, x - w*x = (1-w)*x by intro; ring] at he
  apply mul_left_cancel₀ h'.2.2.1
  rw [← mul_assoc,← mul_assoc (V' 0) _ (L i),hsub,he]
  linear_combination g * d * hl.2.2.2 i

end RamifiedSiegelSeries.Gunji
