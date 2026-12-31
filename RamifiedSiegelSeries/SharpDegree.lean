module

public import RamifiedSiegelSeries.SharpTools

/-!
# Upper and lower degrees of the ramified series (Theorem 2.5)

For any threshold c one can charge c+1 to each of the n−t active
coordinates, plus the sum of the excesses of the valuations over c.
Lowering a largest valuation decreases this excess. In the correction
term, the difference polynomial accounts for the deleted coordinate.
The order statistic of index t makes the bound the sum of exactly the
largest n−t valuations, plus n−t.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial Matrix Finset MeasureTheory
open scoped Classical

variable {n c h : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ}

namespace Sharp

def excess (c : ℕ) (A : Fin n → ℕ) := ∑ i, (A i-c)

theorem excess_cons (c m : ℕ) (A : Fin n → ℕ) :
    excess c (Fin.cons m A) = m-c+excess c A := by
  simp [excess,Fin.sum_univ_succ]

variable [∀ k, Fintype (Level π k)] [∀ k, DecidableEq (Level π k)]

/-- One polynomial controls all characters with the same unit restriction. -/
def Bound (hψ : ConductorZero π ψ) (ω : O → ℂ) (a : Fin n → O) (h : ℕ)
    (t : Fin (n+1)) (D : ℕ) : Prop :=
  ∃ P : ℂ[X], P.natDegree ≤ D ∧ X^(n-t.val) ∣ P ∧
    ∀ (χ : F → ℂ) (f : Block n F → ℂ), TameQuadratic π χ →
      (∀ u : O, IsUnit u → χ (algebraMap O F u) = ω u) →
      StandardSection π χ t f →
      periodSum hψ (diagonal a) f (h+1) = P.eval (χ (algebraMap O F π))⁻¹

variable {hψ : ConductorZero π ψ} {ω : O → ℂ} {a : Fin n → O}
    {D : ℕ} {t : Fin (n+1)}

omit [IsDiscreteValuationRing O] in
theorem Bound.reorder (e : Equiv.Perm (Fin n)) (H : Bound hψ ω (a ∘ e) h t D) :
    Bound hψ ω a h t D := by
  obtain ⟨P,hd,hdiv,he⟩ := H
  refine ⟨P,hd,hdiv,?_⟩
  intro χ f hχ hw hf
  rw [periodSum_reorder hψ hχ hf.1 a e,he χ f hχ hw hf]

theorem Bound.raise (hp : Irreducible π) (ht : IsUnit (2:O)) {r : ℕ} (hr : h ≤ r)
    (ha : ∀ i, a i ∣ π^h) (H : Bound hψ ω a h t D) : Bound hψ ω a r t D := by
  obtain ⟨P,hd,hdiv,he⟩ := H
  refine ⟨P,hd,hdiv,?_⟩
  intro χ f hχ hw hf
  rw [periodSum_diag_lower hp ht hψ hf.1 ha hr,he χ f hχ hw hf]

theorem crude (hp : Irreducible π) (ht : IsUnit (2:O)) (hd : (h+1)*(n-t.val) ≤ D) :
    Bound hψ ω a h t D := by
  obtain ⟨P,hd',H⟩ := periodSum_polynomial hp ht hψ (diagonal a) (h+1) t ω
  exact ⟨P,hd'.trans hd,H⟩

theorem combine (hp : Irreducible π) (ht : IsUnit (2:O)) {d d' : O} {d₀ d₁ : ℕ}
    (hd : π^h ∣ d'-d) (ha : ∀ i, a i ∣ π^(h+1))
    (h₀ : d₀ ≤ D) (h₁ : h+2+d₁ ≤ D)
    (H₀ : Bound hψ ω (Fin.cons d a) (h+1) t.castSucc d₀)
    (H₁ : Bound hψ ω a (h+1) t d₁) :
    Bound hψ ω (Fin.cons d' a) (h+1) t.castSucc D := by
  obtain ⟨P,hP,hdP,heP⟩ := H₀
  obtain ⟨Q,hQ,hdQ,heQ⟩ := H₁
  obtain ⟨L,hL,hdL,heL⟩ := levelDifference_polynomial hp hψ ω a d d' (h+2)
  refine ⟨P+L*Q,natDegree_add_le_of_degree_le (hP.trans h₀)
    (natDegree_mul_le.trans ((Nat.add_le_add hL hQ).trans h₁)),dvd_add hdP ?_,?_⟩
  · rw [Fin.val_castSucc,show n+1-t.val = (n-t.val)+1 by omega,pow_succ']
    exact mul_dvd_mul hdL hdQ
  intro χ f hχ hw hf
  have hg := standardSection_standard hp.not_isUnit hχ.unitParameter hχ.2.1 hχ.2.2.1 t
  have he := periodSum_difference hp ht hψ hχ hd ha hf hg (h+1)
  rw [heP χ f hχ hw hf,heQ χ _ hχ hw hg,heL χ hχ hw] at he
  rw [eval_add,eval_mul,sub_eq_iff_eq_add.mp he,add_comm]

/-- The excess bound, uniform in the summation level. -/
theorem threshold (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (ω : O → ℂ)
    (A : Fin n → ℕ) (a : Fin n → O)
    (ha : ∀ i, π^(A i) ∣ a i ∧ a i ∣ π^(A i))
    (hm : ∀ i, A i ≤ h) (hc : c ≤ h) (t : Fin (n+1)) :
    Bound hψ ω a h t ((c+1)*(n-t.val) + excess c A) := by
  generalize he : excess c A = E
  induction E using Nat.strong_induction_on generalizing n h with
  | ind E ih =>
    by_cases hz : ∀ i, A i ≤ c
    · exact Bound.raise hp ht hc (fun i => (ha i).2.trans (pow_dvd_pow π (hz i)))
        (crude hp ht (Nat.le_add_right _ E))
    by_cases ht' : t.val = n
    · apply crude hp ht
      simp [ht']
    cases n with
    | zero => exact (hz (fun i => Fin.elim0 i)).elim
    | succ n =>
      let t₀ : Fin (n+1) := ⟨t.val,by omega⟩
      have hcast : t = t₀.castSucc := Fin.ext rfl
      rw [hcast, Fin.val_castSucc]
      obtain ⟨j,_,hj⟩ := exists_max_image univ A univ_nonempty
      have hmax (i) := hj i (mem_univ i)
      have hlt : c < A j := lt_of_not_ge fun hl => hz (fun i => (hmax i).trans hl)
      obtain ⟨m,hj'⟩ : ∃ m, A j = m+1 := ⟨A j-1,by omega⟩
      have hmh : m+1 ≤ h := by rw [← hj']; exact hm j
      have hd (i) : a i ∣ π^(m+1) :=
        (ha i).2.trans (pow_dvd_pow π ((hmax i).trans_eq hj'))
      apply Bound.raise hp ht hmh hd
      let e : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 j
      let b := Fin.tail (a ∘ e)
      let B := Fin.tail (A ∘ e)
      have he0 : e 0 = j := Equiv.swap_apply_left _ _
      have hab : a ∘ e = Fin.cons (a j) b := by
        rw [← Fin.cons_self_tail (a ∘ e)]
        simp only [Function.comp_apply,he0,b]
      have hE : E = m+1-c + excess c B := by
        rw [← he,excess,← Equiv.sum_comp e (fun i => A i-c),Fin.sum_univ_succ,
          he0,hj']
        rfl
      have hb (i) : π^(B i) ∣ b i ∧ b i ∣ π^(B i) := ha _
      have hB (i) : B i ≤ m+1 := (hmax _).trans_eq hj'
      have h₁ := ih (excess c B) (by omega) B b hb hB (by omega) t₀ rfl
      let A₀ : Fin (n+1) → ℕ := Fin.cons m B
      let a₀ : Fin (n+1) → O := Fin.cons (π^m) b
      have ha₀ (i : Fin (n+1)) : π^(A₀ i) ∣ a₀ i ∧ a₀ i ∣ π^(A₀ i) := by
        cases i using Fin.cases with
        | zero => simp [a₀,A₀]
        | succ i => simpa [a₀,A₀] using hb i
      have hm₀ (i : Fin (n+1)) : A₀ i ≤ m+1 := by
        cases i using Fin.cases with
        | zero => simp [A₀]
        | succ i => simpa [A₀] using hB i
      have he₀ : excess c A₀ < E := by rw [excess_cons]; omega
      have h₀ := ih (excess c A₀) he₀ A₀ a₀ ha₀ hm₀ (by omega) t₀.castSucc rfl
      apply Bound.reorder e
      rw [hab]
      apply combine hp ht (d := π^m) _ (fun i => hd (e i.succ)) _ _ h₀ h₁
      · exact dvd_sub ((pow_dvd_pow π (show m ≤ A j by omega)).trans (ha j).1) dvd_rfl
      · rw [Fin.val_castSucc]
        omega
      · rw [show n+1-t₀.val = (n-t₀.val)+1 by omega,Nat.mul_succ]
        omega

end Sharp

/-- For sorted valuations the optimal threshold cuts off exactly the first t entries. -/
theorem Sharp.order_statistic {A : Fin n → ℕ} (hA : Monotone A) (hm : ∀ i, A i ≤ h)
    (t : Fin (n+1)) :
    ∃ c ≤ h, (c+1)*(n-t.val) + Sharp.excess c A =
      (n-t.val) + ∑ i : Fin n with t.val ≤ i.val, A i := by
  by_cases ht : t.val < n
  · let j : Fin n := ⟨t.val,ht⟩
    refine ⟨A j,hm j,?_⟩
    have hf : (univ.filter (fun i : Fin n => t.val ≤ i.val)) = Ici j := by
      ext i
      simp [j,Fin.le_def]
    have hs : (∑ i ∈ Ici j, A i) = (n-t.val)*A j + Sharp.excess (A j) A := by
      trans ∑ i ∈ Ici j, (A j + (A i - A j))
      · exact sum_congr rfl fun i hi => (Nat.add_sub_of_le (hA (mem_Ici.mp hi))).symm
      rw [sum_add_distrib,sum_const,Fin.card_Ici,smul_eq_mul]
      congr 1
      exact sum_subset (subset_univ _) fun i _ hi =>
        Nat.sub_eq_zero_of_le (hA (le_of_not_ge (mt mem_Ici.mpr hi)))
    rw [hf,hs,Nat.add_mul,Nat.one_mul,mul_comm (A j)]
    omega
  · refine ⟨h,le_rfl,?_⟩
    have hs : (univ.filter (fun i : Fin n => t.val ≤ i.val)) = ∅ := by
      ext i
      simp [show ¬t.val ≤ i.val by omega]
    rw [hs,sum_empty,show n-t.val = 0 by omega,Nat.mul_zero,zero_add,zero_add]
    exact sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hm i)

/-- Theorem 2.5 for the actual series in the uncentered exponent.
Taking the summation cutoff at h+1 requires only an upper bound h on
the valuations. The degree estimate is independent of that cutoff. -/
theorem uncenteredSeries_sharp [Finite (Level π 1)]
    [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] {ω : F → ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ) (hω : TameQuadratic π ω)
    {A : Fin n → ℕ} {a : Fin n → O} (ha : ∀ i, Associated (a i) (π^A i))
    (hA : Monotone A) (t : Fin (n+1)) :
    ∃ P : ℂ[X], P.natDegree ≤ (n-t.val) + ∑ i : Fin n with t.val ≤ i.val, A i ∧
      X^(n-t.val) ∣ P ∧ ∀ σ : ℂ, uncenteredSeries π μ ψ (diagonal a) ω σ t =
        P.eval ((Nat.card (Level π 1) : ℂ) ^ (-σ)) := by
  let : ∀ r, Fintype (Level π r) := fun r => @Fintype.ofFinite _ (level_finite hp.ne_zero r)
  let : ∀ r, DecidableEq (Level π r) := fun _ => Classical.decEq _
  let d := ∑ i, A i
  have hm (i : Fin n) : A i ≤ d := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨c,hc,he⟩ := Sharp.order_statistic hA hm t
  obtain ⟨P,hd,hdiv,H⟩ := Sharp.threshold hp ht hψ (ω ∘ algebraMap O F) A a
    (fun i => ⟨(ha i).dvd',(ha i).dvd⟩) hm hc t
  rw [he] at hd
  let z := (ω (algebraMap O F π))⁻¹
  refine ⟨P.comp (C z * X), ?_, ?_, fun σ => ?_⟩
  · rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le z X).trans natDegree_X_le)).trans
      (by simpa using hd)
  · obtain ⟨Q,hQ⟩ := hdiv
    rw [hQ,mul_comp,pow_comp,X_comp,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hb := PolarBound.diag_of_dvd (π := π) (b := a) (h := d) ht
    (fun i => (ha i).dvd.trans (pow_dvd_pow π (hm i)))
  have hnorm := inverseNorm_spec F hp
  have hχ := hω.inducing_tame hp hnorm n (center n σ)
  have hw : ∀ u : O, IsUnit u →
      centered π ω n (center n σ) (algebraMap O F u) = (ω ∘ algebraMap O F) u :=
    fun _ hu => inducing_unit hnorm n (center n σ) hu
  have hs := H _ _ hχ hw (sectionAt_standard hp hω (center n σ) t)
  have hb' : uncenteredSeries π μ ψ (diagonal a) ω σ t =
      P.eval (centered π ω n (center n σ) (algebraMap O F π))⁻¹ :=
    (siegelSeries_eq_periodSum hl hv hp ht hω hψ hb (center n σ) t).trans hs
  rw [hb',centered_shift π n σ hψ.map_ne,hnorm.2.2,Complex.ofReal_natCast,
    mul_inv,Complex.cpow_neg,eval_comp,eval_mul,eval_C,eval_X]

end RamifiedSiegelSeries.Local
