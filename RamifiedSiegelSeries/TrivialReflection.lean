module

public import RamifiedSiegelSeries.TrivialProducts

/-!
# The trivial-character normalization and reflection

The normalization of arXiv:2504.17245 §3.1 and the equivalence of
the two vector equations. This algebraic result does not assume or
establish the analytic continuation of global Eisenstein series.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji.Trivial
open Matrix Finset

variable (p X Y : ℂ) {n : ℕ}

def gamma (i : ℕ) : ℂ := (X-1)/(X-p^i) * Gunji.gamma p X 1 i

def reversal (n : ℕ) : Square n :=
  Matrix.of fun i j => if i.rev = j then gamma p X j.val / gamma p Y i.val else 0

def reflection (n : ℕ) : Square n :=
  C p Y n * reversal p X Y n * B p X n

def completed (v : Fin (n+1) → ℂ) (i : Fin (n+1)) : ℂ :=
  gamma p X i.val * (B p X n *ᵥ v) i

variable {p X Y}

theorem Generic.reflect (h : Generic p X n) (hp : p ≠ 0) (hx : X ≠ 0)
    (hy : Y = p^(n+1)/X) : Generic p Y n := by
  refine ⟨h.1.reflect hp hx hy, ?_⟩
  intro k hk he
  rw [hy] at he
  apply h.2 (n+1-k) (by omega)
  apply mul_left_cancel₀ (pow_ne_zero k hp)
  rw [← (div_eq_iff hx).mp he,← pow_add,Nat.add_sub_of_le hk]

theorem Generic.gamma_ne (h : Generic p X n) (i : Fin (n+1)) :
    gamma p X i.val ≠ 0 := by
  have h0 := h.2 0 (by omega)
  rw [pow_zero] at h0
  exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr h0)
    (sub_ne_zero.mpr (h.2 _ (by omega)))) (h.1.gamma_ne one_ne_zero i)

theorem reversal_apply (v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (reversal p X Y n *ᵥ v) i =
      gamma p X i.rev.val / gamma p Y i.val * v i.rev := by
  simp [reversal, Matrix.mulVec, dotProduct, ite_mul]

theorem reversal_inv (h : Generic p X n) (h' : Generic p Y n) :
    reversal p Y X n * reversal p X Y n = 1 := by
  apply Matrix.mulVec_injective
  funext v i
  rw [← mulVec_mulVec, reversal_apply, reversal_apply, Fin.rev_rev, one_mulVec]
  have ha := h.gamma_ne i
  have hb := h'.gamma_ne i.rev
  field_simp

theorem reflection_inv (hp : Good p) (hx : X ≠ 0) (hy : Y = p^(n+1)/X)
    (h : Generic p X n) :
    reflection p Y X n * reflection p X Y n = 1 := by
  have h' := h.reflect hp.1 hx hy
  unfold reflection
  simp only [mul_assoc]
  rw [← mul_assoc (B p Y n),B_mul_C hp h',one_mul,
    ← mul_assoc (reversal p Y X n),reversal_inv h h',one_mul,C_mul_B hp h]

/-- The completed reversal law is equivalent to the cusp matrix equation. -/
theorem completed_iff (hp : Good p) (hx : X ≠ 0) (hy : Y = p^(n+1)/X)
    (h : Generic p X n) (u v : Fin (n+1) → ℂ) :
    (∀ i, completed p Y v i = completed p X u i.rev) ↔
      v = reflection p X Y n *ᵥ u := by
  have h' := h.reflect hp.1 hx hy
  have eq : (∀ i, completed p Y v i = completed p X u i.rev) ↔
      B p Y n *ᵥ v = reversal p X Y n *ᵥ (B p X n *ᵥ u) := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    rw [reversal_apply,completed,completed,div_mul_eq_mul_div,eq_div_iff (h'.gamma_ne i),mul_comm]
  rw [eq,reflection,← mulVec_mulVec,← mulVec_mulVec]
  constructor
  · intro he
    rw [← he,mulVec_mulVec,C_mul_B hp h',one_mulVec]
  intro he
  rw [he,mulVec_mulVec,B_mul_C hp h',one_mulVec]

theorem reversal_eigen (hp : p ≠ 0) (hx : X ≠ 0) (hy : Y = p^(n+1)/X) :
    diagonal (eigen p Y n) * reversal p X Y n =
      (p^τ n / X^n) • (reversal p X Y n * diagonal (eigen p X n)) := by
  apply Matrix.ext
  intro i j
  rw [diagonal_mul,Matrix.smul_apply,mul_diagonal,smul_eq_mul]
  by_cases he : i.rev = j
  · rw [eigen_reflect hp hx hy,he,mul_assoc,mul_comm (reversal p X Y n i j)]
  simp [reversal,he]

/-- The cusp reversal intertwines the reflected local U(p) actions. -/
theorem M_reflection (hp : Good p) (hx : X ≠ 0) (hy : Y = p^(n+1)/X) (h : Generic p X n) :
    M p Y n * reflection p X Y n =
      (p^τ n / X^n) • (reflection p X Y n * M p X n) :=
  transport (M_mul_C hp (h.reflect hp.1 hx hy))
    (reversal_eigen hp.1 hx hy) (B_mul_M hp (h.1.simple hp)).symm

end RamifiedSiegelSeries.Gunji.Trivial
