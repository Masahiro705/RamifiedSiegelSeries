module

public import RamifiedSiegelSeries.GunjiRise
public import RamifiedSiegelSeries.RawMatrix

/-!
# The two neighboring entries in the triangular eigenbasis

The tridiagonal Krawtchouk operator is diagonal on the columns of
`fullK` and commutes with the full intertwiner. In Gunji's basis its
transpose has a single lower diagonal. The first upper diagonal only
uses the first nontrivial coefficient of each triangular change of basis.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Finset Matrix

variable {n : ℕ} {q X χ β : ℂ} {i j : Fin (n+1)}

def J (q β : ℂ) (n : ℕ) : Square n := Matrix.of fun i j =>
  (if j.val+1=i.val then β*(q^i.val-1) else 0) +
  (if i.val+1=j.val then (q^n-q^i.val)/β else 0)

private theorem pred_sum (i : Fin (n+1)) (f : ℕ → ℂ) :
    (∑ j : Fin (n+1), if j.val+1 = i.val then f j.val else 0) =
    if 0 < i.val then f (i.val-1) else 0 := by
  by_cases h : 0 < i.val
  · let k : Fin (n+1) := ⟨i.val-1,by omega⟩
    rw [sum_eq_single_of_mem k (mem_univ k),ite_eq_left h,ite_eq_left
      (show k.val+1 = i.val by dsimp [k]; omega)]
    · intro j _ hj
      exact ite_eq_right (fun e => hj (Fin.ext (by dsimp [k]; omega)))
  · rw [ite_eq_right h]
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)

private theorem J_apply (q β : ℂ) (i : Fin (n+1)) (g : ℕ → ℂ) :
    (∑ k : Fin (n+1), J q β n i k * g k.val) =
    β*(q^i.val-1) * g (i.val-1) + (q^n-q^i.val)/β * g (i.val+1) := by
  simp only [J,of_apply,add_mul,ite_mul,zero_mul,sum_add_distrib]
  congr 1
  · rw [pred_sum i (fun k => β*(q^i.val-1)*g k)]
    split
    · rfl
    · rename_i h
      simp [show i.val = 0 by omega]
  · by_cases h : i.val < n
    · let k : Fin (n+1) := ⟨i.val+1,by omega⟩
      rw [sum_eq_single_of_mem k (mem_univ k),ite_eq_left (show i.val+1 = k.val from rfl)]
      · intro j _ hj
        exact ite_eq_right (fun e => hj (Fin.ext e.symm))
    · have he : i.val = n := by omega
      simp [he]

private theorem BJ (q X χ β : ℂ) (i k : Fin (n+1)) :
    (B q X χ n * (J q β n)ᵀ) i k =
      β*(q^k.val-1) * b q X χ i.val (k.val-1) +
      (q^n-q^k.val)/β * b q X χ i.val (k.val+1) := by
  rw [Matrix.mul_apply,← J_apply q β k (b q X χ i.val)]
  exact sum_congr rfl fun l _ => mul_comm _ _

private theorem BJ_zero (q X χ β : ℂ) {i k : Fin (n+1)} (h : k.val+1 < i.val) :
    (B q X χ n * (J q β n)ᵀ) i k = 0 := by
  rw [BJ,b,ite_eq_right (by omega),b,ite_eq_right (by omega)]
  ring

private theorem BJ_lower (q X χ β : ℂ) (hij : i.val+1=j.val) :
    (B q X χ n * (J q β n)ᵀ) j i = (q^n-q^i.val)/β := by
  rw [BJ,b,ite_eq_right (by omega),hij]
  simp [b]

theorem J_lower (_hs : Simple q X n) (hij : i.val+1=j.val) :
    (B q X χ n * (J q β n)ᵀ * C q X χ n) j i = (q^n-q^i.val)/β := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ i),C_diag,mul_one,BJ_lower q X χ β hij]
  intro k _ hk
  by_cases h : i < k
  · rw [C_upper χ _ _ h,mul_zero]
  · rw [BJ_zero _ _ _ _ (show k.val+1 < j.val by omega),zero_mul]

private theorem c_two (q X χ : ℂ) (k : ℕ) :
    c q X χ k (k+2) = -b q X χ k (k+2) := by
  simp [c,b,show 2 / 2 = (1:ℕ) by decide]
  rw [← neg_sub (d q X k) (d q X (k+2)),div_neg_eq_neg_div]

theorem J_upper (_hs : Simple q X n) (hij : i.val+1=j.val) :
    (B q X χ n * (J q β n)ᵀ * C q X χ n) i j = rise q X χ β n i.val := by
  let L := B q X χ n * (J q β n)ᵀ
  let g (k : ℕ) := (q^n-q^k)/β * (-b q X χ k (i.val+1))
  have he (k : Fin (n+1)) :
      L i k * C q X χ n k j =
        (if k = j then L i j else 0) + (if k.val+1=i.val then g k.val else 0) := by
    by_cases hk : k = j
    · subst k
      simp [show j.val+1 ≠ i.val by omega]
    rw [ite_eq_right hk,zero_add]
    split
    next h =>
      have hh : k.val+2=j.val := by omega
      change (B q X χ n * (J q β n)ᵀ) i k * c q X χ k.val j.val = _
      rw [BJ_lower q X χ β h,← hh,c_two]
      dsimp [g]
      rw [show i.val+1 = k.val+2 by omega]
    next h =>
      by_cases ht : j < k
      · rw [C_upper χ _ _ ht,mul_zero]
      by_cases hl : k.val+1 < i.val
      · rw [show L i k = 0 from BJ_zero _ _ _ _ hl,zero_mul]
      have hc : C q X χ n k j = 0 := by
        change c q X χ k.val j.val = _
        rw [c,ite_eq_right (by omega)]
      rw [hc,mul_zero]
  rw [Matrix.mul_apply,sum_congr rfl (fun k _ => he k),sum_add_distrib,
    sum_ite_eq',ite_eq_left (mem_univ _),pred_sum]
  unfold L
  rw [BJ,← hij,Nat.add_sub_cancel,show b q X χ i.val i.val = 1 by simp [b]]
  unfold rise g
  split <;> ring

variable {q : ℝ} {u : ℂ}

/-- The gauged Krawtchouk columns are eigenvectors of the adjacency matrix. -/
theorem J_fullK (hq : 1 < q) (hb : β ≠ 0) (n : ℕ) :
    J q β n * fullK q β n = fullK q β n *
      diagonal (fun j : Fin (n+1) => (q:ℂ)^(n-j.val) - (q:ℂ)^j.val) := by
  ext i j
  let v := cFullCol q 1 n j.val
  let g (k : ℕ) := β^k * v ⟨min k n,by omega⟩
  have hg (k : Fin (n+1)) : fullK q β n k j = g k.val := by
    simp [fullK,cFullCol,g,v,min_eq_left (show k.val ≤ n by omega)]
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  simp_rw [hg]
  rw [J_apply]
  trans β^i.val * cT q n v i
  · rw [cT_apply,mul_add]
    unfold g
    simp only [min_eq_left (show i.val-1 ≤ n by omega)]
    congr 1
    · by_cases hi : i.val = 0
      · simp [hi]
      rw [show β^i.val = β * β^(i.val-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
      ring
    · rw [pow_succ]
      field_simp
  · have he := congrFun (cT_fullCol hq (show j.val ≤ n by omega)) i
    unfold g v
    simp only [he,Pi.smul_apply,smul_eq_mul,min_eq_left (show i.val ≤ n by omega)]
    ring

/-- Commutation on the original indices follows by cancelling the common
eigenbasis on the right. -/
theorem J_raw (hq : 1 < q) (hb : β ≠ 0) (hu : u ≠ 0)
    (hr : Full.Regular q (u*q/(q:ℂ)^n) n) :
    J q β n * rawMatrix q u β n = rawMatrix q u β n * J q β n := by
  have hM : rawMatrix q u β n * fullK q β n = fullK q β n *
      diagonal (fun j : Fin (n+1) => β^n * fullEval q u n j) := by
    ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    exact raw_eigen hq hu hr β (show j.val ≤ n by omega) i
  apply (fullK_isUnit hq hb n).mul_right_cancel
  rw [Matrix.mul_assoc,Matrix.mul_assoc,hM,J_fullK hq hb,← Matrix.mul_assoc,← Matrix.mul_assoc,
    J_fullK hq hb,hM,Matrix.mul_assoc,Matrix.mul_assoc,diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp only [mul_comm]

end RamifiedSiegelSeries.Gunji
