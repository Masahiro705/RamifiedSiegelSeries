module

public import RamifiedSiegelSeries.GunjiUpReflection

/-!
# Trivial-character cusp matrix and its reduction to the parity-preserving matrix

Use the parameter X = p^s and omit the common weight scalar, as for
the quadratic matrix. Here χ is trivial, so both parities occur.
A two-diagonal transformation J connects the matrix in §2.2 of
Gunji, arXiv:2504.17245, to the parity-preserving algebraic family at
parameter p⁻¹. No character with value p⁻¹ at −1 is being assumed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji.Trivial
open Matrix Finset

variable (p X : ℂ) {n : ℕ}

/-- At either gap 2r or 2r+1 the exponent in the numerator is r(r+1). -/
def entry (i j : ℕ) : ℂ :=
  if i ≤ j then
    X^i / p^τ j * p^(((j-i)/2)*((j-i)/2+1)) *
      (∏ k ∈ Ioc i j, (p^k-1)) / (∏ k ∈ Ioc 0 ((j-i)/2), (p^(2*k)-1))
  else 0

def M (n : ℕ) : Square n := tri n (entry p X)

@[simp] theorem M_apply (i j : Fin (n+1)) :
    M p X n i j = entry p X i.val j.val := rfl

@[simp] theorem entry_diag (i : ℕ) : entry p X i i = X^i / p^τ i := by
  simp [entry]

theorem M_upper : Upper (M p X n) := fun _ _ h => ite_eq_right (by omega)

def jump (i j : ℕ) : ℂ := if i+1 = j then p^(i+1)-1 else 0

def J (n : ℕ) : Square n :=
  diagonal (fun i => X - p^(i.val+1)) - tri n (jump p)

def J' (n : ℕ) : Square n :=
  diagonal (fun i => X - p^i.val) + tri n (jump p)

theorem jump_left (A : ℕ → ℕ → ℂ) (ha : ∀ i j, j < i → A i j = 0) (i j : Fin (n+1)) :
    (tri n (jump p) * tri n A) i j = (p^(i.val+1)-1) * A (i.val+1) j.val := by
  rw [Matrix.mul_apply]
  simp only [tri,of_apply,jump]
  by_cases h : i.val+1 < n+1
  · let k : Fin (n+1) := ⟨i.val+1,h⟩
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · simp [k]
    intro l _ hl
    have hn : i.val+1 ≠ l.val := fun he => hl (Fin.ext he.symm)
    simp [hn]
  rw [ha (i.val+1) j.val (by omega),mul_zero]
  exact sum_eq_zero fun k _ => by simp [show i.val+1 ≠ k.val by omega]

theorem jump_right (A : ℕ → ℕ → ℂ) (i j : Fin (n+1)) :
    (tri n A * tri n (jump p)) i j = A i.val (j.val-1) * (p^j.val-1) := by
  rw [Matrix.mul_apply]
  simp only [tri,of_apply,jump]
  by_cases h : 1 ≤ j.val
  · let k : Fin (n+1) := ⟨j.val-1,by omega⟩
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · simp [k,Nat.sub_add_cancel h]
    intro l _ hl
    have hn : l.val+1 ≠ j.val := fun he => hl (Fin.ext (show l.val=j.val-1 by omega))
    simp [hn]
  simp [show j.val = 0 by omega]

private theorem form {i j r : ℕ} (h : i ≤ j) (hr : (j-i)/2 = r) :
    entry p X i j = X^i / p^τ j * p^(r*(r+1)) *
      (∏ k ∈ Ioc i j, (p^k-1)) / (∏ k ∈ Ioc 0 r, (p^(2*k)-1)) := by
  rw [entry,ite_eq_left h,hr]

variable {p}

theorem entry_even (hp : p ≠ 0) {i j r : ℕ} (he : i+2*r=j) :
    Gunji.entry p X p⁻¹ i j = entry p X i j / p^(2*r) := by
  rw [entry_step _ _ _ he,form p X (r := r) (by omega) (by omega),
    show r*(r+1) = r^2+r by ring,pow_add,pow_mul' p 2 r,inv_pow]
  field_simp

theorem τ_succ (j : ℕ) : τ (j+1) = τ j + (j+1) := by
  have := τ_twice (j+1)
  have := τ_twice j
  unfold τ
  rw [show (j+1)*(j+1+1) = j*(j+1)+2*(j+1) by ring]
  omega

private theorem front (p : ℂ) {i j : ℕ} (h : i < j) :
    ∏ k ∈ Ioc i j, (p^k-1) = (p^(i+1)-1)*(∏ k ∈ Ioc (i+1) j, (p^k-1)) := by
  rw [← prod_Ioc_consecutive (fun k => p^k-1) (Nat.le_succ i) h, Nat.Ioc_succ_singleton,
    prod_singleton]

private theorem odd_step (hp : p ≠ 0) {i j r : ℕ} (h : i+2*r+1=j) :
    (p^(i+1)-1)*entry p X (i+1) j = X * entry p X i j ∧
    p^(i+1)*entry p X i j = Gunji.entry p X p⁻¹ i (j-1) * (p^j-1) := by
  constructor
  · rw [form p X (r := r) (by omega) (by omega),form p X (r := r) (by omega) (by omega),
      front p (show i < j by omega),pow_succ X i]
    ring
  · subst j
    rw [Nat.add_sub_cancel,entry_even X hp rfl, form p X (r := r) (by omega) (by omega),
      form p X (r := r) (by omega) (by omega),prod_Ioc_succ_top (show i ≤ i+2*r by omega),
      τ_succ,pow_add p (τ _),show p^(i+2*r+1) = p^(i+1)*p^(2*r) by rw [← pow_add];congr 1;omega]
    field_simp

private theorem even_step (hp : Good p) {i j r : ℕ} (he : i+2*(r+1)=j) :
    (p^(i+1)-1) * entry p X (i+1) j = X * (entry p X i j - Gunji.entry p X p⁻¹ i j) := by
  have hp0 := hp.1
  have hf : (∏ k ∈ Ioc 0 r, (p^(2*k)-1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (hp.2 _ (Nat.mul_pos (by decide) (mem_Ioc.mp hk).1))
  have hg := sub_ne_zero.mpr (hp.2 (2*(r+1)) (by omega))
  rw [entry_even X hp0 he,form p X (r := r) (by omega) (by omega),
    form p X (r := r+1) (by omega) (by omega),front p (show i < j by omega),
    prod_Ioc_succ_top (Nat.zero_le r),pow_succ X i,show (r+1)*(r+1+1) = r*(r+1)+2*(r+1) by ring,
    pow_add p (r*(r+1))]
  field_simp

theorem entry_intertwining (hp : Good p) (i j : ℕ) :
    (X-p^(i+1)) * entry p X i j - (p^(i+1)-1)*entry p X (i+1) j =
      Gunji.entry p X p⁻¹ i j * (X-p^(j+1)) - Gunji.entry p X p⁻¹ i (j-1) * (p^j-1) := by
  rcases lt_trichotomy i j with hi|hi|hi
  · by_cases ho : (j-i)%2=1
    · obtain ⟨h1,h2⟩ := odd_step X hp.1 (show i+2*((j-i)/2)+1=j by omega)
      rw [entry_off _ _ _ (by omega),h1,← h2]
      ring
    let r := (j-i-2)/2
    have he : i+2*(r+1)=j := by unfold r; omega
    rw [even_step X hp he, entry_off p X p⁻¹ (i := i) (j := j-1) (by omega), entry_even X hp.1 he,
      show p^(j+1) = p^(i+1)*p^(2*(r+1)) by rw [← pow_add];congr 1;omega]
    have hp0 := hp.1
    field_simp
    ring
  · subst j
    cases i with
    | zero => simp [entry,τ]
    | succ i => simp [entry,Gunji.entry,mul_comm]
  · simp [entry,Gunji.entry,show ¬i≤j by omega,show ¬i+1≤j by omega,show ¬i≤j-1 by omega]

/-- The reduction holds at every X, even at spectrum collisions. -/
theorem J_mul_M (hp : Good p) (n : ℕ) :
    J p X n * M p X n = Gunji.M p X p⁻¹ n * J p X n := by
  change J p X n * tri n (entry p X) = tri n (Gunji.entry p X p⁻¹) * J p X n
  ext i j
  rw [J,sub_mul,mul_sub,Matrix.sub_apply,Matrix.sub_apply,diagonal_mul,mul_diagonal,
    jump_left p (entry p X) (fun _ _ h => ite_eq_right (by omega)),jump_right]
  exact entry_intertwining X hp _ _

end RamifiedSiegelSeries.Gunji.Trivial
