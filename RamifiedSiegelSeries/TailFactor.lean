module

public import RamifiedSiegelSeries.BlockMass
public import RamifiedSiegelSeries.TailDecomp

/-!
# Factorization of a nonnegative tail at the highest label

Removing the highest label leaves all the geometric factors at smaller
labels unchanged. Pairs from distinct parts contribute exactly the
inversions of the binary word indicating the chosen positions.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.TailSplit
open Finset
open scoped Classical

variable (p : Params) {n : ℕ} {c : Config n}
variable (S : Finset (Fin n)) (s : Fin S.card → Fin S.card) (d : Config Sᶜ.card)

theorem factor_low (hd : d ∈ dom Sᶜ.card) {l : ℕ} (hl : l < height d) :
    tailFactor p (assemble S s d) l = tailFactor p d l := by
  have he := label_used hd hl
  have hg : ∃ i, (assemble S s d).b i = l := by
    obtain ⟨j,hj⟩ := he
    exact ⟨ix Sᶜ j, (lo_b S s d j).trans hj⟩
  unfold tailFactor
  rw [ite_eq_left he, ite_eq_left hg, sum_ix S]
  simp [hl.not_ge]

theorem factor_high (hn : S.Nonempty) :
    tailFactor p (assemble S s d) (height d) = (p.q^Q n - 1)⁻¹ := by
  let i : Fin S.card := ⟨0,card_pos.mpr hn⟩
  have he : ∃ j, (assemble S s d).b j = height d := ⟨ix S i,hi_b S s d i⟩
  simp [tailFactor, he, assemble_le]

theorem factor_trunc (c : Config n) {k : ℕ} (hk : k ≤ n) (hu : ∀ i, c.b i < k) :
    ∏ l ∈ range n, tailFactor p c l = ∏ l ∈ range k, tailFactor p c l := by
  symm
  apply prod_subset (range_mono hk)
  intro l _ hl
  have he : ¬ ∃ i, c.b i = l := by
    rintro ⟨i,rfl⟩
    exact hl (mem_range.mpr (hu i))
  simp only [tailFactor, ite_eq_right he]

theorem factor_product (hn : S.Nonempty) (hd : d ∈ dom Sᶜ.card) :
    ∏ l ∈ range n, tailFactor p (assemble S s d) l =
      (∏ l ∈ range Sᶜ.card, tailFactor p d l) * (p.q^Q n - 1)⁻¹ := by
  have h : height d + 1 ≤ n := (height_le hd).trans_lt (complement_lt S hn)
  rw [factor_trunc p _ h (fun i => Nat.lt_succ_of_le (assemble_le S s d i)),
    prod_range_succ, factor_high p S s d hn, factor_trunc p d (height_le hd) (below d)]
  exact congrArg (· * _) (prod_congr rfl (fun _ hl => factor_low p S s d hd (mem_range.mp hl)))

theorem geometric (hn : S.Nonempty) (hd : d ∈ dom Sᶜ.card) (hq : p.q ≠ 0) :
    tailWeight p (assemble S s d) n =
      p.q^Q n * (p.q^Q n - 1)⁻¹ * ((p.q⁻¹)^Q Sᶜ.card * tailWeight p d Sᶜ.card) := by
  unfold tailWeight
  rw [factor_product p S s d hn hd, inv_pow, ← mul_assoc ((p.q ^ Q Sᶜ.card)⁻¹),
    inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul]
  ac_rfl

theorem row_zero (hc : c ∈ dom n) (i : Fin n) :
    row p (fun _ => 0) (fun _ => 0) c n i =
      (if c.s i = i then 1-p.q⁻¹ else if i < c.s i then (1-p.q⁻¹)*p.q⁻¹ else 1) *
      ∏ j, if j < i then (if c.b i < c.b j then p.q⁻¹ else 1) *
        (if c.b i = c.b j ∧ i < c.s j ∧ c.s i < c.s j then p.q⁻¹ else 1) else 1 := by
  simp [row, point, pair, rho, depth_zero hc, label_lt hc]

theorem row_high (hc : assemble S s d ∈ dom n) (i : Fin S.card) :
    row p (fun _ => 0) (fun _ => 0) (assemble S s d) n (ix S i) =
      (if s i = i then 1-p.q⁻¹ else if i < s i then (1-p.q⁻¹)*p.q⁻¹ else 1) *
      ∏ j, if j < i ∧ i < s j ∧ s i < s j then p.q⁻¹ else 1 := by
  rw [row_zero p hc, prod_ix S]
  simp [show ∀ j, ¬ height d < d.b j from fun j => (below d j).not_gt,
    show ∀ j, height d ≠ d.b j from fun j => (below d j).ne', ite_and]

theorem row_low (hc : assemble S s d ∈ dom n) (hd : d ∈ dom Sᶜ.card) (i : Fin Sᶜ.card) :
    row p (fun _ => 0) (fun _ => 0) (assemble S s d) n (ix Sᶜ i) =
      (∏ j, if ix S j < ix Sᶜ i then p.q⁻¹ else 1) *
      row p (fun _ => 0) (fun _ => 0) d Sᶜ.card i := by
  rw [row_zero p hc, row_zero p hd, prod_ix S]
  simp [below d i, (below d i).ne, mul_left_comm]

def cross (r : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin n, if j < i ∧ j ∈ S ∧ i ∉ S then r else 1

theorem cross_eq (r : ℂ) :
    cross S r = ∏ i, ∏ j, if ix S j < ix Sᶜ i then r else 1 := by
  unfold cross
  rw [prod_ix S]
  simp
  apply prod_congr rfl
  intro i _
  rw [prod_ix S]
  simp

theorem row_product (hc : assemble S s d ∈ dom n) (hd : d ∈ dom Sᶜ.card) :
    ∏ i, row p (fun _ => 0) (fun _ => 0) (assemble S s d) n i =
      blockWeight p.q⁻¹ s * (cross S p.q⁻¹ *
        ∏ i, row p (fun _ => 0) (fun _ => 0) d Sᶜ.card i) := by
  rw [prod_ix S, cross_eq]
  simp only [row_high p S s d hc, row_low p S s d hc hd, prod_mul_distrib, blockWeight]

theorem weight_assemble (hn : S.Nonempty) (hs : Function.Involutive s) (hd : d ∈ dom Sᶜ.card)
    (hq : p.q ≠ 0) :
    weight p (fun _ => 0) (fun _ => 0) (assemble S s d) n =
      (p.q^Q n * (p.q^Q n - 1)⁻¹) *
        (cross S p.q⁻¹ * (p.q⁻¹)^Q (n-S.card) * blockWeight p.q⁻¹ s) *
        weight p (fun _ => 0) (fun _ => 0) d Sᶜ.card := by
  have h : n-S.card = Sᶜ.card := by rw [card_compl, Fintype.card_fin]
  unfold weight
  rw [geometric p S s d hn hd hq, row_product p S s d (assemble_mem S s d hn hs hd) hd,h]
  ac_rfl

end RamifiedSiegelSeries.Insertion.TailSplit
