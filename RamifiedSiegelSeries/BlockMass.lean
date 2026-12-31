module

public import RamifiedSiegelSeries.InsertionWeights

/-!
# The mass of the involutions in one block

If the first index is paired with j+1, every one of the j intermediate
indices contributes exactly one extra nesting or crossing factor. All
other factors are those of the involution on the remaining indices.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion
open Finset
open scoped Classical

def blockWeight (r : ℂ) {n : ℕ} (s : Fin n → Fin n) : ℂ :=
  ∏ i, ((if s i = i then 1-r else if i < s i then (1-r)*r else 1) *
    ∏ j, if j < i ∧ i < s j ∧ s i < s j then r else 1)

def blockMass (r : ℂ) (n : ℕ) : ℂ :=
  ∑ s : Fin n → Fin n with Function.Involutive s, blockWeight r s

variable {n : ℕ}

namespace BlockMass

private def fixed (s : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.cons 0 (fun i => (s i).succ)

@[simp] private theorem fixed_zero (s : Fin n → Fin n) : fixed s 0 = 0 := by simp [fixed]

@[simp] private theorem fixed_succ (s : Fin n → Fin n) (i : Fin n) :
    fixed s i.succ = (s i).succ := by simp [fixed]

private theorem fixed_invol (s : Fin n → Fin n) :
    Function.Involutive (fixed s) ↔ Function.Involutive s := by
  constructor
  · intro h i
    simpa using h i.succ
  · intro h i
    cases i using Fin.cases <;> simp [h _]

private theorem fixed_surj (s : Fin (n+1) → Fin (n+1)) (h : Function.Involutive s) (h0 : s 0 = 0) :
    ∃ t, Function.Involutive t ∧ fixed t = s := by
  have hs (i : Fin n) : ∃ j : Fin n, j.succ = s i.succ := by
    have hn : s i.succ ≠ 0 := fun e => i.succ_ne_zero (h.injective (e.trans h0.symm))
    generalize s i.succ = k at *
    cases k using Fin.cases
    · exact (hn rfl).elim
    · exact ⟨_,rfl⟩
  choose t ht using hs
  have he : fixed t = s := by funext i; cases i using Fin.cases <;> simp [h0,ht]
  exact ⟨t,(fixed_invol t).mp (he.symm ▸ h),he⟩

private theorem fixed_weight (r : ℂ) (s : Fin n → Fin n) :
    blockWeight r (fixed s) = (1-r) * blockWeight r s := by
  unfold blockWeight
  rw [Fin.prod_univ_succ]
  simp only [fixed_zero,fixed_succ,Fin.succ_inj,Fin.succ_lt_succ_iff,ite_true]
  simp [Fin.prod_univ_succ]

private def paired (j : Fin (n+1)) (s : Fin n → Fin n) : Fin (n+2) → Fin (n+2) :=
  Fin.cons j.succ (j.insertNth 0 fun i => (j.succAbove (s i)).succ)

variable (j : Fin (n+1)) (s : Fin n → Fin n)

@[simp] private theorem paired_zero : paired j s 0 = j.succ := by simp [paired]

@[simp] private theorem paired_partner : paired j s j.succ = 0 := by simp [paired]

@[simp] private theorem paired_rest (i : Fin n) :
    paired j s (j.succAbove i).succ = (j.succAbove (s i)).succ := by simp [paired]

private theorem paired_invol : Function.Involutive (paired j s) ↔ Function.Involutive s := by
  constructor
  · intro h i
    simpa using h (j.succAbove i).succ
  · intro h i
    cases i using Fin.cases
    · simp
    · rename_i k
      cases k using Fin.succAboveCases j <;> simp [h _]

private theorem paired_surj (f : Fin (n+2) → Fin (n+2)) (h : Function.Involutive f)
    (h0 : f 0 = j.succ) : ∃ t, Function.Involutive t ∧ paired j t = f := by
  have hj : f j.succ = 0 := h0 ▸ h 0
  have hf (i : Fin n) : ∃ k, (j.succAbove k).succ = f (j.succAbove i).succ := by
    have hn : f (j.succAbove i).succ ≠ 0 := fun e =>
      j.succAbove_ne i (Fin.succ_inj.mp (h.injective (e.trans hj.symm)))
    have hk : f (j.succAbove i).succ ≠ j.succ := fun e =>
      (j.succAbove i).succ_ne_zero (h.injective (e.trans h0.symm))
    generalize f (j.succAbove i).succ = l at *
    cases l using Fin.cases
    · exact (hn rfl).elim
    · rename_i l
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show l ≠ j by simpa using hk)
      exact ⟨_,rfl⟩
  choose t ht using hf
  have he : paired j t = f := by
    funext i
    cases i using Fin.cases
    · exact (paired_zero _ _).trans h0.symm
    · rename_i k
      cases k using Fin.succAboveCases j <;> simp [hj,ht]
  exact ⟨t,(paired_invol j t).mp (he.symm ▸ h),he⟩

private theorem prod_decomp (f : Fin (n+2) → ℂ) :
    (∏ i, f i) = f 0 * (f j.succ * ∏ i, f (j.succAbove i).succ) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succAbove _ j]

private theorem midprod (r : ℂ) :
    (∏ i : Fin n, if j.succAbove i < j then r else 1) = r^j.val := by
  have hh : (∏ i : Fin (n+1), if i < j then r else 1) = r^j.val := by
    rw [← prod_filter, show (univ.filter fun i => i < j) = Iio j by ext; simp,
      prod_const,Fin.card_Iio]
  simpa using (Fin.prod_univ_succAbove (fun i => if i < j then r else (1:ℂ)) j).symm.trans hh

private def vertex (r : ℂ) (s : Fin n → Fin n) (i : Fin n) :=
  if s i = i then 1-r else if i < s i then (1-r)*r else 1

private def edge (r : ℂ) (s : Fin n → Fin n) (i k : Fin n) :=
  if k < i ∧ i < s k ∧ s i < s k then r else 1

private theorem paired_weight (r : ℂ) :
    blockWeight r (paired j s) = ((1-r)*r) * r^j.val * blockWeight r s := by
  let f := paired j s
  let k (i : Fin n) := (j.succAbove i).succ
  let row (i : Fin (n+2)) := vertex r f i * ∏ l, edge r f i l
  have h0 : row 0 = (1-r)*r := by simp [row,vertex,edge,f]
  have hj : row j.succ = ∏ i, edge r f j.succ (k i) := by
    unfold row
    rw [prod_decomp j]
    simp [vertex,edge,k,f,j.succ_ne_zero.symm]
  have hrest (i : Fin n) : edge r f j.succ (k i) * row (k i) =
      (if j.succAbove i < j then r else 1) * (vertex r s i * ∏ l, edge r s i l) := by
    have hv : vertex r f (k i) = vertex r s i := by
      simp [vertex,k,f,Fin.succAbove_lt_succAbove_iff]
    have he (l : Fin n) : edge r f (k i) (k l) = edge r s i l := by
      simp [edge,k,f,Fin.succAbove_lt_succAbove_iff]
    have hz : edge r f (k i) j.succ = 1 := by simp [edge,k,f]
    have hm : edge r f j.succ (k i) * edge r f (k i) 0 =
        (if j.succAbove i < j then r else 1) := by
      rcases lt_or_gt_of_ne (j.succAbove_ne (s i)) with hl|hl
      · simp [edge,k,f,hl,hl.not_gt]
      · simp [edge,k,f,hl,hl.not_gt]
    unfold row
    rw [prod_decomp j, hv, hz, one_mul]
    change _ * (_ * (_ * ∏ l, edge r f (k i) (k l))) = _
    simp_rw [he]
    rw [← hm]
    ring
  change (∏ i, row i) = _ * ∏ i, (vertex r s i * ∏ l, edge r s i l)
  rw [prod_decomp j, h0, hj, ← prod_mul_distrib]
  change _ * (∏ i, edge r f j.succ (k i) * row (k i)) = _
  simp_rw [hrest]
  rw [prod_mul_distrib,midprod]
  ring

private def part (r : ℂ) (i : Fin (n+1)) :=
  ∑ s ∈ (univ.filter (fun t : Fin (n+1) → Fin (n+1) => Function.Involutive t))
    with s 0 = i, blockWeight r s

private theorem part_zero (r : ℂ) (n : ℕ) :
    part r (0 : Fin (n+1)) = (1-r) * blockMass r n := by
  rw [part,blockMass,mul_sum]
  symm
  apply sum_bij (fun t _ => fixed t)
  · intro t ht
    simp [fixed_invol,(mem_filter.mp ht).2]
  · intro x _ y _ he
    funext i
    simpa using congrFun he i.succ
  · intro t ht
    simp only [mem_filter,mem_univ,true_and] at ht
    obtain ⟨u,hu,h⟩ := fixed_surj t ht.1 ht.2
    exact ⟨u, by simp [hu], h⟩
  · exact fun t _ => (fixed_weight r t).symm

private theorem part_succ (r : ℂ) :
    part r j.succ = ((1-r)*r) * r^j.val * blockMass r n := by
  rw [part,blockMass,mul_sum]
  symm
  apply sum_bij (fun t _ => paired j t)
  · intro t ht
    simp [paired_invol,(mem_filter.mp ht).2]
  · intro x _ y _ he
    funext i
    simpa using congrFun he (j.succAbove i).succ
  · intro t ht
    simp only [mem_filter,mem_univ,true_and] at ht
    obtain ⟨u,hu,h⟩ := paired_surj j t ht.1 ht.2
    exact ⟨u, by simp [hu], h⟩
  · exact fun t _ => (paired_weight j t r).symm

private theorem parts (r : ℂ) (n : ℕ) :
    blockMass r (n+1) = ∑ i : Fin (n+1), part r i := by
  unfold blockMass part
  exact (sum_fiberwise (univ.filter (fun t : Fin (n+1) → Fin (n+1) => Function.Involutive t))
    (fun s : Fin (n+1) → Fin (n+1) => s 0) (blockWeight r)).symm

end BlockMass
open BlockMass

theorem blockMass_zero (r : ℂ) : blockMass r 0 = 1 := by
  have h (s : Fin 0 → Fin 0) : Function.Involutive s := fun i => Fin.elim0 i
  simp [blockMass,h,blockWeight]

theorem blockMass_one (r : ℂ) : blockMass r 1 = 1-r := by
  rw [parts r 0, Fin.sum_univ_one, part_zero,blockMass_zero,mul_one]

theorem blockMass_step (r : ℂ) (n : ℕ) :
    blockMass r (n+2) = (1-r)*blockMass r (n+1) + r*(1-r^(n+1))*blockMass r n := by
  rw [parts r (n+1), Fin.sum_univ_succ, part_zero]
  congr 1
  have hs (j : Fin (n+1)) :
      part r j.succ = r * (r^j.val - r^(j.val+1)) * blockMass r n := by
    rw [part_succ, pow_succ]
    ring
  simp_rw [hs]
  rw [← sum_mul, ← mul_sum, Fin.sum_univ_eq_sum_range (fun k => r^k-r^(k+1)),
    sum_range_sub' (fun k => r^k),pow_zero]

end RamifiedSiegelSeries.Insertion
