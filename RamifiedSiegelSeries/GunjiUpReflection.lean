module

public import RamifiedSiegelSeries.GunjiUpProducts
public import RamifiedSiegelSeries.GunjiUpTransfer

/-!
# Gunji's completed reversal in cusp coordinates

The local matrix algebra of arXiv:2306.10696, Theorems 1.2 and 1.3,
in the quadratic case. The parameter ε denotes εₚ p^(-1/2).
The theorem for vectors is an equivalence, valid for arbitrary vectors.
An application to global Eisenstein series still needs the analytic
functional equation in one of the two bases.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Matrix Finset

variable (p X Y χ ε : ℂ) {n : ℕ}

/-- Only the integer powers from 2 through 2n can obstruct the
normalizations or the simple spectrum of the auxiliary operator. -/
def Regular (p X : ℂ) (n : ℕ) := ∀ k : ℕ, 2 ≤ k → k ≤ 2*n → X^2 ≠ p^k

def gamma (i : ℕ) : ℂ :=
  ε^i * ∏ k ∈ range (i/2),
    (X^2-p^(2*(k+1))) / (X^2-p^(2*i+1-2*(k+1)))

def reversal (n : ℕ) : Square n :=
  Matrix.of fun i j => if i.rev = j then gamma p X ε j.val / gamma p Y ε i.val else 0

def reflection (n : ℕ) : Square n :=
  C p Y χ n * reversal p X Y ε n * B p X χ n

def completed (v : Fin (n+1) → ℂ) (i : Fin (n+1)) : ℂ :=
  gamma p X ε i.val * (B p X χ n *ᵥ v) i

variable {p X Y ε}

theorem Regular.simple (h : Regular p X n) (hp : Good p) : Simple p X n :=
  fun i j hij hj => d_ne hp hij (h _ (by omega) (by omega))

theorem Regular.reflect (h : Regular p X n) (hp : p ≠ 0) (hx : X ≠ 0)
    (hy : Y = p^(n+1)/X) : Regular p Y n := by
  intro k hk hk' he
  have he' : (p^(n+1))^2 = p^k * X^2 := by
    rw [hy,div_pow] at he
    exact (div_eq_iff (pow_ne_zero _ hx)).mp he
  apply h (2*(n+1)-k) (by omega) (by omega)
  apply mul_left_cancel₀ (pow_ne_zero k hp)
  rw [← he',← pow_mul,← pow_add]
  congr 1; omega

theorem Regular.gamma_ne (h : Regular p X n) (hε : ε ≠ 0) (i : Fin (n+1)) :
    gamma p X ε i.val ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ hε) (prod_ne_zero_iff.mpr ?_)
  intro k hk
  have := mem_range.mp hk
  exact div_ne_zero (sub_ne_zero.mpr (h _ (by omega) (by omega)))
    (sub_ne_zero.mpr (h _ (by omega) (by omega)))

theorem reversal_apply (v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (reversal p X Y ε n *ᵥ v) i =
      gamma p X ε i.rev.val / gamma p Y ε i.val * v i.rev := by
  simp [reversal, Matrix.mulVec, dotProduct, ite_mul]

theorem reversal_inv (h : Regular p X n) (h' : Regular p Y n) (hε : ε ≠ 0) :
    reversal p Y X ε n * reversal p X Y ε n = 1 := by
  apply Matrix.mulVec_injective
  funext v i
  rw [← mulVec_mulVec, reversal_apply, reversal_apply, Fin.rev_rev, one_mulVec]
  have ha := h.gamma_ne hε i
  have hb := h'.gamma_ne hε i.rev
  field_simp

theorem reflection_inv (hp : Good p) (hx : X ≠ 0) (hy : Y = p^(n+1)/X)
    (h : Regular p X n) (hε : ε ≠ 0) :
    reflection p Y X χ ε n * reflection p X Y χ ε n = 1 := by
  have h' := h.reflect hp.1 hx hy
  unfold reflection
  simp only [mul_assoc]
  rw [← mul_assoc (B p Y χ n),B_mul_C χ (h'.simple hp),one_mul,
    ← mul_assoc (reversal p Y X ε n),reversal_inv h h' hε,one_mul,C_mul_B χ (h.simple hp)]

/-- The completed reversal law is equivalent to the cusp matrix equation. -/
theorem completed_iff (hp : Good p) (hx : X ≠ 0) (hy : Y = p^(n+1)/X)
    (h : Regular p X n) (hε : ε ≠ 0) (u v : Fin (n+1) → ℂ) :
    (∀ i, completed p Y χ ε v i = completed p X χ ε u i.rev) ↔
      v = reflection p X Y χ ε n *ᵥ u := by
  have h' := h.reflect hp.1 hx hy
  have hs := h'.simple hp
  have eq : (∀ i, completed p Y χ ε v i = completed p X χ ε u i.rev) ↔
      B p Y χ n *ᵥ v = reversal p X Y ε n *ᵥ (B p X χ n *ᵥ u) := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    rw [reversal_apply,completed,completed,div_mul_eq_mul_div,eq_div_iff (h'.gamma_ne hε i),mul_comm]
  rw [eq,reflection,← mulVec_mulVec,← mulVec_mulVec]
  constructor
  · intro he
    rw [← he,mulVec_mulVec,C_mul_B χ hs,one_mulVec]
  intro he
  rw [he,mulVec_mulVec,B_mul_C χ hs,one_mulVec]

theorem reversal_eigen (hp : p ≠ 0) (hx : X ≠ 0) (hy : Y = p^(n+1)/X) :
    diagonal (eigen p Y n) * reversal p X Y ε n =
      (p^τ n / X^n) • (reversal p X Y ε n * diagonal (eigen p X n)) := by
  apply Matrix.ext
  intro i j
  rw [diagonal_mul,Matrix.smul_apply,mul_diagonal,smul_eq_mul]
  by_cases he : i.rev = j
  · rw [eigen_reflect hp hx hy,he,mul_assoc,mul_comm (reversal p X Y ε n i j)]
  simp [reversal,he]

/-- The cusp reversal intertwines the reflected local U(p) actions. -/
theorem M_reflection (hp : Good p) (hx : X ≠ 0) (hy : Y = p^(n+1)/X) (hs : Simple p X n) :
    M p Y χ n * reflection p X Y χ ε n =
      (p^τ n / X^n) • (reflection p X Y χ ε n * M p X χ n) :=
  transport (M_mul_C χ hp (simple_reflect hp.1 hx hy hs))
    (reversal_eigen hp.1 hx hy) (B_mul_M χ hp hs).symm

end RamifiedSiegelSeries.Gunji
