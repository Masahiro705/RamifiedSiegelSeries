module

public import RamifiedSiegelSeries.DegreeStep

/-! # Sharpness at every strict cut for the local series

Use descending valuations, so deleting the first coordinate removes
one of the largest valuations. The bound for the lowered vector uses
the original threshold even when the lowered list is no longer ordered.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Polynomial
open scoped Classical

variable {m n h c : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] {z : ℂ} {A : Fin n → ℕ} {α : Fin n → O} {t : Fin (n+1)}

namespace Sharp

/-- Exactly n−t entries lie strictly above c. For t=0 the threshold
zero is allowed even when some entries are units. -/
def Gap (A : Fin n → ℕ) (t : Fin (n+1)) (c : ℕ) : Prop :=
  (t.val = 0 ∧ c = 0) ∨ (∀ i, c < A i ↔ i.val < n-t.val)

theorem gap_top (hgap : Gap A t c) :
    (c+1)*(n-t.val) + excess c A = (n-t.val) + ∑ i : Fin n with i.val < n-t.val, A i := by
  rcases hgap with ⟨ht,rfl⟩ | he
  · simp [ht,excess]
  have hcard : #{i : Fin n | i.val < n-t.val} = n-t.val := by
    apply (Eq.trans · (Fintype.card_fin (n-t.val)))
    exact card_bij (fun i hi => (⟨i.val,(mem_filter.mp hi).2⟩ : Fin (n-t.val)))
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val (n-t.val)) h))
      (fun j _ => ⟨⟨j.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,j.isLt⟩,rfl⟩)
  have hs : (∑ i : Fin n with i.val < n-t.val, A i) = (n-t.val)*c + excess c A := by
    trans ∑ i : Fin n with i.val < n-t.val, (c + (A i-c))
    · exact sum_congr rfl fun i hi =>
        (Nat.add_sub_of_le ((he i).mpr (mem_filter.mp hi).2).le).symm
    rw [sum_add_distrib,sum_const,hcard,smul_eq_mul]
    congr 1
    exact sum_subset (filter_subset _ _) fun i hi hn =>
      Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hi,(he i).mp h⟩)))
  rw [hs]
  ring

variable [∀ k, Fintype (Level π k)]

def Exact (hψ : ConductorZero π ψ) (ω : F → ℂ) (a : Fin n → O) (h : ℕ)
    (t : Fin (n+1)) (D : ℕ) : Prop :=
  ∃ P : ℂ[X], P ≠ 0 ∧ P.natDegree = D ∧
    ∀ (χ : F → ℂ) (f : Block n F → ℂ), TameQuadratic π χ →
      (∀ u : O, IsUnit u → χ (algebraMap O F u) = ω (algebraMap O F u)) →
      StandardSection π χ t f →
      periodSum hψ (diagonal a) f (h+1) = P.eval (χ (algebraMap O F π))⁻¹

variable (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))

include hp ht hω hz

theorem exact_base (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ c)
    (hc : c ≤ h) (hgap : Gap A t c) :
    Exact hψ ω (diagonalData π A α) h t ((c+1)*(n-t.val) + excess c A) := by
  have ha (i) : π^A i ∣ diagonalData π A α i ∧ diagonalData π A α i ∣ π^A i :=
    ⟨dvd_mul_right _ _,(hα i).dvd_mul_right.mp dvd_rfl⟩
  have hx : excess c A = 0 := sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hm i)
  have hb := threshold hp ht hψ (ω ∘ algebraMap O F) A _ ha (fun i => (hm i).trans hc) hc t
  have he : (c+1)*(n-t.val) + excess c A = n-t.val := by
    rw [hx,add_zero]
    rcases hgap with ⟨_,rfl⟩ | h'
    · simp
    have hn : n-t.val = 0 := by
      by_contra hne
      let i : Fin n := ⟨0,by omega⟩
      exact (hm i).not_gt ((h' i).mpr (by simp [i];omega))
    simp [hn]
  rw [he] at hb ⊢
  obtain ⟨P,hd,hdiv,H⟩ := hb
  have hz0 : z ≠ 0 := fun h => (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  let T := (ω (algebraMap O F π))⁻¹
  let p := fixedParams hψ ω z T
  have hT : p.pi*p.T ≠ 0 := by
    have hw := hω.map_inv hψ.map_ne
    have he : ω (algebraMap O F π) ≠ 0 := by
      intro eq
      have H' := hω.1 (algebraMap O F π) (algebraMap O F π)⁻¹
      rw [mul_inv_cancel₀ hψ.map_ne,hω.one,eq,zero_mul] at H'
      exact one_ne_zero H'
    exact mul_ne_zero one_ne_zero (inv_ne_zero he)
  have hh := periodSum_rank_coeff hp ht hψ hω (p := p) hz (mul_div_cancel₀ _ hz0)
    (one_mul T).symm A α hα (fun i => (hm i).trans hc) t
  rw [H ω _ hω (fun _ _ => rfl) (standardSection_tame hp hω t)] at hh
  have hn : P ≠ 0 := by
    intro h0
    rw [h0,eval_zero] at hh
    rcases hgap with ⟨ht0,rfl⟩ | h'
    · have hv : (∑ i, A i) = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hm i)
      rw [ht0,Nat.sub_zero,rankPolynomial,hv,rankPoly] at hh
      exact unitRankPoly_top hz0 (fixed_g_ne hp hψ hω hz T) hT _
        (fun i => hω.2.2.1 _ (hα i).neg) hh.symm
    have hk : n-t.val = 0 := by
      by_contra hne
      let i : Fin n := ⟨0,by omega⟩
      exact (hm i).not_gt ((h' i).mpr (by simp [i];omega))
    rw [hk,rankPolynomial,rankPoly_zero] at hh
    exact zero_ne_one hh
  exact ⟨P,hn,le_antisymm hd (by simpa using natDegree_le_of_dvd hdiv hn),H⟩

theorem strict (hα : ∀ i, IsUnit (α i)) (hA : Antitone A)
    (hm : ∀ i, A i ≤ h) (hc : c ≤ h) (hgap : Gap A t c) :
    Exact hψ ω (diagonalData π A α) h t ((c+1)*(n-t.val) + excess c A) := by
  induction n generalizing h with
  | zero => exact exact_base hp ht hψ hω hz hα (fun i => Fin.elim0 i) hc hgap
  | succ n ih =>
    by_cases hmax : A 0 ≤ c
    · exact exact_base hp ht hψ hω hz hα (fun i => (hA (Fin.zero_le i)).trans hmax) hc hgap
    have ht' : t.val ≤ n := by
      rcases hgap with ⟨h,_⟩|H
      · omega
      have := (H 0).mp (lt_of_not_ge hmax)
      rw [Fin.val_zero] at this
      omega
    let t' : Fin (n+1) := ⟨t.val,by omega⟩
    have hcast : t = t'.castSucc := Fin.ext rfl
    let B := Fin.tail A
    let β := Fin.tail α
    let d := A 0 - 1
    have hd : A 0 = d+1 := by unfold d; omega
    have hmh : d+1 ≤ h := hd ▸ hm 0
    have hB (i) : B i ≤ d+1 := (hA (Fin.zero_le i.succ)).trans_eq hd
    have hb (i) : IsUnit (β i) := hα _
    have hgap' : Gap B t' c := by
      rcases hgap with h0|H
      · exact Or.inl h0
      right
      intro i
      change c < A i.succ ↔ i.val < n-t.val
      rw [H,Fin.val_succ]
      omega
    obtain ⟨Q,hQ,hdegQ,hvalQ⟩ := ih (A := B) hb
      (fun _ _ h => hA (Fin.succ_le_succ_iff.mpr h)) hB (by omega : c ≤ d+1) hgap'
    let A₀ : Fin (n+1) → ℕ := Fin.cons d B
    have ha (i) : π^A₀ i ∣ diagonalData π A₀ α i ∧ diagonalData π A₀ α i ∣ π^A₀ i :=
      ⟨dvd_mul_right _ _,(hα i).dvd_mul_right.mp dvd_rfl⟩
    have hm₀ (i) : A₀ i ≤ d+1 := by cases i using Fin.cases <;> simp [A₀,hB]
    obtain ⟨P,hP,_,hvalP⟩ := threshold hp ht hψ (ω ∘ algebraMap O F) A₀ _ ha hm₀
      (by omega : c ≤ d+1) t'.castSucc
    obtain ⟨L,hL,hdegL,_,hvalL⟩ := step_degree hp ht hψ hω hz hb (hα 0) hB
    have he : excess c A = d+1-c + excess c B := by
      rw [excess,Fin.sum_univ_succ,hd]; rfl
    have hs : (L*Q).natDegree = (c+1)*(n+1-t.val) + excess c A := by
      rw [natDegree_mul hL hQ,hdegL,hdegQ,he,show n+1-t.val = (n-t'.val)+1 by simp [t'];omega,
        Nat.mul_succ]
      omega
    have hlt : P.natDegree < (L*Q).natDegree := by
      rw [hs,he]
      rw [Fin.val_castSucc,show t'.val = t.val from rfl,excess_cons] at hP
      omega
    have hdeg := (natDegree_add_eq_right_of_natDegree_lt hlt).trans hs
    have hn : P+L*Q ≠ 0 := by
      intro hz'
      have h' := natDegree_add_eq_right_of_natDegree_lt hlt
      rw [hz',natDegree_zero] at h'
      omega
    refine ⟨P+L*Q,hn,hdeg,fun χ f hχ hw hf => ?_⟩
    rw [hcast] at hf
    have ha' (i) : diagonalData π A α i ∣ π^(d+1) :=
      (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π ((hA (Fin.zero_le i)).trans_eq hd)) _)
    have hd' : π^d ∣ π^(d+1)*α 0 - π^d*α 0 :=
      dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _) (dvd_mul_right _ _)
    have hd'' (i) : diagonalData π B β i ∣ π^(d+1) := ha' i.succ
    have hg := standardSection_tame hp hχ t'
    have H := periodSum_difference hp ht hψ hχ hd' hd'' hf hg (d+1)
    have hu : diagonalData π A α = Fin.cons (π^(d+1)*α 0) (diagonalData π B β) := by
      ext i
      cases i using Fin.cases with
      | zero => simp [diagonalData,hd]
      | succ i => rw [Fin.cons_succ]; rfl
    have hv : diagonalData π A₀ α = Fin.cons (π^d*α 0) (diagonalData π B β) := by
      ext i
      cases i using Fin.cases with
      | zero => simp [A₀,diagonalData]
      | succ i => simp only [Fin.cons_succ,diagonalData,A₀]; rfl
    rw [← hu,← hv,hvalP _ _ hχ hw hf,hvalL χ hχ hw,hvalQ _ _ hχ hw hg] at H
    rw [periodSum_diag_lower hp ht hψ hf.1 ha' hmh,eval_add,eval_mul,sub_eq_iff_eq_add.mp H,add_comm]

end Sharp
open MeasureTheory

/-- Equality in the sum-of-largest-exponents bound. The valuations are
in descending order, and c separates the top n−t from the remaining t.
For t=0 one can always take c=0. -/
theorem uncenteredSeries_exact_degree [Finite (Level π 1)]
    [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hα : ∀ i, IsUnit (α i)) (hA : Antitone A)
    (hgap : Sharp.Gap A t c) :
    ∃ P : ℂ[X], P ≠ 0 ∧
      P.natDegree = (n-t.val) + ∑ i : Fin n with i.val < n-t.val, A i ∧
      ∀ σ : ℂ, uncenteredSeries π μ ψ (diagonal (diagonalData π A α)) ω σ t =
        P.eval ((Nat.card (Level π 1) : ℂ) ^ (-σ)) := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let h := c + ∑ i, A i
  have hm (i : Fin n) : A i ≤ h :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)
  have hz : (Real.sqrt (Nat.card (Level π 1)) : ℂ)^2 = (Nat.card (Level π 1) : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  obtain ⟨P,hP,hd,H⟩ := Sharp.strict hp ht hψ hω hz hα hA hm (Nat.le_add_right _ _) hgap
  let w := (ω (algebraMap O F π))⁻¹
  have hw : w ≠ 0 := by
    apply inv_ne_zero
    intro eq
    have h' := hω.1 (algebraMap O F π) (algebraMap O F π)⁻¹
    rw [mul_inv_cancel₀ hψ.map_ne,hω.one,eq,zero_mul] at h'
    exact one_ne_zero h'
  have he : (P.comp (C w * X)).natDegree = P.natDegree := by
    rw [natDegree_comp,natDegree_C_mul hw,natDegree_X,mul_one]
  refine ⟨P.comp (C w * X),?_,he.trans (hd.trans (Sharp.gap_top hgap)),fun σ => ?_⟩
  · intro hn
    by_cases hh : P.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hh,C_comp] at hn
      exact hP ((eq_C_of_natDegree_eq_zero hh).trans hn)
    rw [hn,natDegree_zero] at he
    exact hh he.symm
  have hb : PolarBound π h (diagonal (diagonalData π A α)) :=
    PolarBound.diag_of_dvd ht (fun i =>
      (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hm i)) _))
  have hr := inverseNorm_spec F hp
  have hs := H _ _ (hω.inducing_tame hp hr n (center n σ))
    (fun _ ha => inducing_unit hr n (center n σ) ha) (sectionAt_standard hp hω (center n σ) t)
  rw [uncenteredSeries,siegelSeries_eq_periodSum hl hv hp ht hω hψ hb,hs,eval_comp,
    eval_mul,eval_C,eval_X]
  congr 1
  change (centered π ω n (center n σ) (algebraMap O F π))⁻¹ = _
  rw [centered_shift _ _ _ hψ.map_ne,hr.2.2,Complex.ofReal_natCast,mul_inv,Complex.cpow_neg]

end RamifiedSiegelSeries.Local
