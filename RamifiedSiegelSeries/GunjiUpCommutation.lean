module

public import RamifiedSiegelSeries.GunjiUp

/-!
# A commuting operator for the quadratic U(p) action

Both adjacent ratios of the triangular entries telescope. Clearing
one factor p^(2r)−1 yields commutation with a matrix having only
the main and second upper diagonals, including at the two boundaries.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Finset Matrix

variable (p X χ : ℂ) {n : ℕ}

def tri (n : ℕ) (A : ℕ → ℕ → ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => A i.val j.val

theorem D_tri (A : ℕ → ℕ → ℂ) (ha : ∀ i j, j < i → A i j = 0) (i j : Fin (n+1)) :
    (D p X χ n * tri n A) i j =
      d p X i.val * A i.val j.val + f p χ i.val * A (i.val+2) j.val := by
  rw [D, add_mul, Matrix.add_apply, diagonal_mul, Matrix.mul_apply]
  simp only [tri, of_apply, shift]
  congr 1
  by_cases h : i.val+2 < n+1
  · let k : Fin (n+1) := ⟨i.val+2,h⟩
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · simp [k]
    intro l _ hl
    have hn : i.val+2 ≠ l.val := fun he => hl (Fin.ext he.symm)
    simp [hn]
  rw [ha (i.val+2) j.val (by omega),mul_zero]
  exact sum_eq_zero fun k _ => by simp [show i.val+2 ≠ k.val by omega]

theorem tri_D (A : ℕ → ℕ → ℂ) (i j : Fin (n+1)) :
    (tri n A * D p X χ n) i j =
      A i.val j.val * d p X j.val +
        (if 2 ≤ j.val then A i.val (j.val-2) * f p χ (j.val-2) else 0) := by
  rw [D, mul_add, Matrix.add_apply, mul_diagonal, Matrix.mul_apply]
  simp only [tri, of_apply, shift]
  congr 1
  by_cases h : 2 ≤ j.val
  · let k : Fin (n+1) := ⟨j.val-2,by omega⟩
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · simp [k,h]
    intro l _ hl
    have hn : l.val+2 ≠ j.val := by
      intro he
      exact hl (Fin.ext (show l.val = j.val-2 by omega))
    simp [hn]
  rw [ite_eq_right h]
  exact sum_eq_zero fun k _ => by simp [show k.val+2 ≠ j.val by omega]

theorem entry_off {i j : ℕ} (h : ¬ (i ≤ j ∧ (j-i)%2 = 0)) :
    entry p X χ i j = 0 := ite_eq_right h

theorem entry_step {i j r : ℕ} (h : i+2*r=j) :
    entry p X χ i j =
      X^i / p^τ j * χ^r * p^(r^2) * (∏ k ∈ Ioc i j, (p^k-1)) /
        (∏ k ∈ Ioc 0 r, (p^(2*k)-1)) := by
  unfold entry
  rw [ite_eq_left (by omega), show (j-i)/2 = r by omega]

theorem τ_step (j : ℕ) : τ (j+2) = τ j + (2*j+3) := by
  unfold τ
  rw [show (j+2)*(j+2+1) = j*(j+1)+2*(2*j+3) by ring]
  omega

theorem prod_two (p : ℂ) (i : ℕ) :
    ∏ k ∈ Ioc i (i+2), (p^k-1) = (p^(i+1)-1) * (p^(i+2)-1) := by
  rw [prod_Ioc_succ_top (Nat.le_succ i), Nat.Ioc_succ_singleton, prod_singleton]

variable {p}

def Good (p : ℂ) := p ≠ 0 ∧ ∀ k : ℕ, 0 < k → p^k ≠ 1

theorem left_ratio (hp : Good p) {i j r : ℕ} (h : i+2*(r+1)=j) :
    f p χ i * entry p X χ (i+2) j =
      -(X^2 / p^j) * (p^(2*(r+1))-1) * entry p X χ i j := by
  have hp' := hp.1
  have hg := sub_ne_zero.mpr (hp.2 (2*(r+1)) (by omega))
  have hpow : p^j = p^(i+1) * p^(2*r+1) := by rw [← pow_add]; congr 1; omega
  rw [entry_step _ _ _ (show i+2+2*r=j by omega), entry_step _ _ _ h,
    ← prod_Ioc_consecutive (fun k => p^k-1) (show i ≤ i+2 by omega) (show i+2 ≤ j by omega),
    prod_two, prod_Ioc_succ_top (Nat.zero_le r), hpow, pow_succ χ, pow_add X,
    show (r+1)^2 = r^2+(2*r+1) by ring, pow_add p (r^2)]
  unfold f
  have hf : (∏ k ∈ Ioc 0 r, (p^(2*k)-1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (hp.2 _ (Nat.mul_pos (by decide) (mem_Ioc.mp hk).1))
  field_simp

theorem right_ratio (hp : Good p) {i j r : ℕ} (h : i+2*r=j) :
    entry p X χ i j * f p χ j =
      -p^(i+1) * (p^(2*(r+1))-1) * entry p X χ i (j+2) := by
  have hp' := hp.1
  have hg := sub_ne_zero.mpr (hp.2 (2*(r+1)) (by omega))
  have hpow : p^(2*j+3) = p^(j+1) * p^(i+1) * p^(2*r+1) := by
    rw [← pow_add,← pow_add]; congr 1; omega
  rw [entry_step _ _ _ h, entry_step _ _ _ (show i+2*(r+1)=j+2 by omega),
    ← prod_Ioc_consecutive (fun k => p^k-1) (show i ≤ j by omega) (show j ≤ j+2 by omega),
    prod_two, prod_Ioc_succ_top (Nat.zero_le r), τ_step, pow_add p (τ j), hpow, pow_succ χ,
    show (r+1)^2 = r^2+(2*r+1) by ring, pow_add p (r^2)]
  unfold f
  have hf : (∏ k ∈ Ioc 0 r, (p^(2*k)-1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (hp.2 _ (Nat.mul_pos (by decide) (mem_Ioc.mp hk).1))
  field_simp


variable {X}

theorem d_sub (hp : p ≠ 0) (X : ℂ) {i j r : ℕ} (h : i+r=j) :
    d p X i - d p X j = (p^r-1) * (X^2 / p^j - p^(i+1)) := by
  have hu : p^(j+1) = p^(i+1)*p^r := by rw [← pow_add]; congr 1; omega
  unfold d
  rw [hu, ← h, pow_add p i r]
  field_simp
  ring

theorem d_ne (hp : Good p) {i j : ℕ} (hij : i < j) (hx : X^2 ≠ p^(i+j+1)) :
    d p X i ≠ d p X j := by
  apply sub_ne_zero.mp
  rw [d_sub hp.1 X (Nat.add_sub_of_le hij.le)]
  refine mul_ne_zero (sub_ne_zero.mpr (hp.2 _ (by omega))) (sub_ne_zero.mpr ?_)
  intro he
  apply hx
  rw [(div_eq_iff (pow_ne_zero _ hp.1)).mp he, ← pow_add]
  congr 1; omega

theorem D_mul_M (hp : Good p) (X χ : ℂ) (n : ℕ) :
    D p X χ n * M p X χ n = M p X χ n * D p X χ n := by
  change D p X χ n * tri n (entry p X χ) = tri n (entry p X χ) * D p X χ n
  ext i j
  rw [D_tri _ _ _ _ (fun i j h => entry_off _ _ _ (by omega)),tri_D]
  by_cases h : i.val+2 ≤ j.val ∧ (j.val-i.val)%2 = 0
  · let r := (j.val-i.val-2)/2
    have he : i.val+2*(r+1)=j.val := by unfold r; omega
    rw [ite_eq_left (show 2 ≤ j.val by omega),left_ratio X χ hp he,
      right_ratio X χ hp (show i.val+2*r=j.val-2 by omega),
      Nat.sub_add_cancel (show 2 ≤ j.val by omega)]
    have hu := d_sub hp.1 X he
    rw [sub_eq_iff_eq_add.mp hu]
    ring
  rw [entry_off p X χ (i := i.val+2) (j := j.val) (by omega), mul_zero, add_zero]
  have hh : (if 2 ≤ j.val then entry p X χ i.val (j.val-2) * f p χ (j.val-2) else 0) = 0 := by
    split
    · rw [entry_off p X χ (by omega),zero_mul]
    rfl
  rw [hh,add_zero]
  by_cases hi : i.val = j.val
  · rw [hi,mul_comm]
  rw [entry_off p X χ (by omega),zero_mul,mul_zero]

end RamifiedSiegelSeries.Gunji
