module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Tactic.Ring

/-!
# Fourier sums over spanning tuples

We first prove the shifted finite binomial theorem directly on intervals
in the subspace lattice. Marking a vector in an intermediate subspace gives
a difference equation under dilation by the cardinal of the field. This
avoids choosing bases, counting flags by division, or imposing a bound on
the number of columns.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset Filter Topology
open scoped Classical

def mobius (q : ℂ) (c : ℕ) : ℂ := ∏ i ∈ range c, -(q ^ i)

theorem mobius_eq (q : ℂ) (c : ℕ) :
    mobius q c = (-1) ^ c * q ^ (c.choose 2) := by
  induction c with
  | zero => simp [mobius]
  | succ c ih =>
    unfold mobius at *
    rw [prod_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, pow_succ]
    ring

/-- The product form without negative powers of the field cardinal. -/
def value (q x : ℂ) (k d : ℕ) : ℂ :=
  mobius q k * ∏ i ∈ range d, (x - q ^ (k+i))

theorem value_zero (q : ℂ) (k d : ℕ) :
    value q 0 k d = mobius q (k + d) := by
  simp [value, mobius, prod_range_add]

theorem value_shift (q x : ℂ) (k d : ℕ) :
    value q (q*x) k (d+1) - value q x k (d+1) =
      (q ^ (d+1) - 1) * x * value q x k d := by
  unfold value
  rw [prod_range_succ', prod_range_succ (fun i => x - q^(k+i)), add_zero]
  have h : (∏ i ∈ range d, (q*x - q^(k+(i+1)))) =
      q ^ d * ∏ i ∈ range d, (x - q^(k+i)) := by
    simp_rw [← Nat.add_assoc, pow_succ q (k+_), mul_comm _ q, ← mul_sub,
      prod_mul_distrib, prod_const, card_range]
  rw [h, pow_add, pow_succ]
  ring

private theorem eq_of_dilate {q : ℂ} (hq : 1 < ‖q‖) (f : ℂ → ℂ) (hf : Continuous f)
    (h₀ : f 0 = 0) (h : ∀ x, f (q*x) = f x) (x : ℂ) : f x = 0 := by
  have hn : q ≠ 0 := by intro he; simp [he] at hq; exact not_lt_of_ge zero_le_one hq
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (x := q⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq)
  have hl : Tendsto (fun n : ℕ => f (q⁻¹ ^ n * x)) atTop (𝓝 (f 0)) :=
    (hf.tendsto 0).comp (by simpa using ht.mul_const x)
  have he : ∀ n : ℕ, f (q⁻¹ ^ n * x) = f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← h (_ * x), pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, ih]
  simp_rw [he, h₀] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]

local instance subspaceFintype : Fintype (Submodule K V) :=
  Fintype.ofInjective (fun S => (S : Set V)) SetLike.coe_injective

def interval (A B : Submodule K V) := univ.filter fun S => A ≤ S ∧ S ≤ B

@[simp] theorem mem_interval {A B S : Submodule K V} :
    S ∈ interval A B ↔ A ≤ S ∧ S ≤ B := by simp [interval]

private def vectors (S : Submodule K V) := univ.filter fun v => v ∈ S

@[simp] private theorem mem_vectors {v : V} {S : Submodule K V} :
    v ∈ vectors S ↔ v ∈ S := by simp [vectors]

variable [Fintype K]
local notation "q" => (Fintype.card K : ℂ)

private theorem vectors_card (S : Submodule K V) :
    ((vectors S).card : ℂ) = q ^ finrank K S := by
  have hc := Module.card_eq_pow_finrank (K := K) (V := S)
  unfold vectors
  rw [← Fintype.card_subtype (fun x => x ∈ S)]
  exact_mod_cast hc

private theorem diff_card {A S : Submodule K V} (h : A ≤ S) :
    ((vectors S \ vectors A).card : ℂ) =
      q ^ finrank K A * (q ^ (finrank K S - finrank K A) - 1) := by
  have hs : vectors A ⊆ vectors S := by
    intro v hv
    exact mem_vectors.mpr (h (mem_vectors.mp hv))
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs), vectors_card, vectors_card,
    mul_sub, ← pow_add, Nat.add_sub_of_le (Submodule.finrank_mono h), mul_one]

/-- Count pairs consisting of an intermediate subspace and a marked vector
outside the lower endpoint, with arbitrary weights on the subspaces. -/
private theorem marked_sum {A B : Submodule K V} (w : Submodule K V → ℂ) :
    (∑ v ∈ vectors B \ vectors A, ∑ S ∈ interval (A ⊔ Submodule.span K {v}) B, w S) =
      ∑ S ∈ interval A B, (q ^ finrank K A * (q ^ (finrank K S - finrank K A) - 1)) * w S := by
  have ht (v : V) : interval (A ⊔ Submodule.span K {v}) B =
      (interval A B).filter fun S => v ∈ S := by
    ext S
    simp only [mem_interval, mem_filter, sup_le_iff, Submodule.span_singleton_le_iff_mem]
    tauto
  simp_rw [ht, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨ha,hb⟩ := mem_interval.mp hS
  have he : ((vectors B \ vectors A).filter fun v => v ∈ S) = vectors S \ vectors A := by
    ext v
    simp only [mem_filter, Finset.mem_sdiff, mem_vectors]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hb h.1,h.2⟩,h.1⟩⟩
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, diff_card ha]

private def mass (A B : Submodule K V) (k : ℕ) (x : ℂ) : ℂ :=
  ∑ S ∈ interval A B, mobius q (k + (finrank K B - finrank K S)) *
    x ^ (finrank K S - finrank K A)

private theorem mass_zero {A B : Submodule K V} (h : A ≤ B) (k : ℕ) :
    mass A B k 0 = mobius q (k + (finrank K B - finrank K A)) := by
  unfold mass
  rw [sum_eq_single_of_mem A (mem_interval.mpr ⟨le_rfl,h⟩)]
  · simp
  · intro S hS hn
    have ht := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (mem_interval.mp hS).1 (Ne.symm hn))
    rw [zero_pow (by omega : finrank K S - finrank K A ≠ 0), mul_zero]

private theorem mass_shift {A B : Submodule K V} (x : ℂ) (k : ℕ) :
    (∑ v ∈ vectors B \ vectors A,
      x * mass (A ⊔ Submodule.span K {v}) B k x) =
    q ^ finrank K A * (mass A B k (q*x) - mass A B k x) := by
  let w := fun S : Submodule K V => mobius q (k + (finrank K B - finrank K S)) *
    x ^ (finrank K S - finrank K A)
  trans ∑ v ∈ vectors B \ vectors A, ∑ S ∈ interval (A ⊔ Submodule.span K {v}) B, w S
  · refine sum_congr rfl fun v hv => ?_
    have ha : v ∉ A := by simpa using (Finset.mem_sdiff.mp hv).2
    unfold mass
    rw [mul_sum]
    refine sum_congr rfl fun S hs => ?_
    have ht := Submodule.finrank_mono (mem_interval.mp hs).1
    rw [Submodule.finrank_sup_span_singleton ha] at ht ⊢
    unfold w
    rw [mul_left_comm, ← pow_succ', show finrank K S - (finrank K A + 1) + 1 =
      finrank K S - finrank K A by omega]
  · unfold mass
    rw [marked_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    unfold w
    rw [mul_pow]
    ring

/-- Shifted finite binomial theorem on the subspace interval [A, B]. -/
theorem subspace_binomial {A B : Submodule K V} (h : A ≤ B) (k : ℕ) (x : ℂ) :
    (∑ S ∈ interval A B, mobius q (k + (finrank K B - finrank K S)) *
      x ^ (finrank K S - finrank K A)) = value q x k (finrank K B - finrank K A) := by
  change mass A B k x = _
  generalize hd : finrank K B - finrank K A = d
  induction d generalizing A x with
  | zero =>
    have he : A = B := Submodule.eq_of_le_of_finrank_le h (by omega)
    subst A
    have hi : interval B B = {B} := by ext S; simp [le_antisymm_iff, and_comm]
    simp [mass, hi, value]
  | succ d ih =>
    have hq : 1 < ‖q‖ := by
      rw [Complex.norm_natCast]
      exact_mod_cast (Fintype.one_lt_card (α := K))
    apply sub_eq_zero.mp
    refine eq_of_dilate hq (fun y => mass A B k y - value q y k (d+1)) ?_ ?_ ?_ x
    · unfold mass value
      exact (continuous_finsetSum _ fun _ _ =>
        continuous_const.mul (continuous_id.pow _)).sub
        (continuous_const.mul (continuous_finsetProd _ fun _ _ => continuous_id.sub continuous_const))
    · rw [mass_zero h, value_zero, hd, sub_self]
    · intro y
      have he : mass A B k (q*y) - mass A B k y =
          value q (q*y) k (d+1) - value q y k (d+1) := by
        have hn : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        apply mul_left_cancel₀ (pow_ne_zero (finrank K A) hn)
        rw [← mass_shift, value_shift]
        trans ∑ _v ∈ vectors B \ vectors A, y * value q y k d
        · refine sum_congr rfl fun v hv => ?_
          obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hv
          simp only [mem_vectors] at ha hb
          rw [ih (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)) y
              (by rw [Submodule.finrank_sup_span_singleton ha]; omega)]
        · rw [sum_const, nsmul_eq_mul, diff_card h, hd]
          ring
      rw [sub_eq_iff_eq_add.mp he]
      ring

/-- Möbius cancellation isolates tuples spanning the prescribed subspace. -/
theorem mobius_sum (U Y : Submodule K V) :
    (∑ S ∈ interval ⊥ Y with U ≤ S, mobius q (finrank K Y - finrank K S)) =
      if U = Y then (1 : ℂ) else 0 := by
  have hi : ((interval ⊥ Y).filter fun S => U ≤ S) = interval U Y := by
    ext S
    simp [and_comm]
  rw [hi]
  split_ifs with he
  · subst U
    have ht : interval Y Y = {Y} := by ext S; simp [le_antisymm_iff, and_comm]
    simp [ht, mobius]
  by_cases hu : U ≤ Y
  · have hd := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu he)
    have hv : value q 1 0 (finrank K Y - finrank K U) = 0 := by
      unfold value
      rw [prod_eq_zero (mem_range.mpr (show 0 < finrank K Y - finrank K U by omega))
         (by simp), mul_zero]
    simpa [hv] using subspace_binomial hu 0 1
  · have ht : interval U Y = ∅ := eq_empty_iff_forall_notMem.mpr fun S hs =>
      hu ((mem_interval.mp hs).1.trans (mem_interval.mp hs).2)
    rw [ht, sum_empty]

variable {n : ℕ} {ψ : AddChar K ℂ}

/-- Column space of a tuple. -/
def columns (K : Type*) [Field K] [Module K V] (Z : Fin n → V) : Submodule K V :=
  Submodule.span K (Set.range Z)

omit [Fintype V] [Fintype K] in
theorem columns_le {Z : Fin n → V} {S : Submodule K V} :
    columns K Z ≤ S ↔ ∀ i, Z i ∈ S := by
  rw [columns, Submodule.span_le, Set.range_subset_iff]
  rfl

private def negTrace (C : V →ₗ[K] (Fin n → K)) (S : Submodule K V) :
    (Fin n → S) →+ K where
  toFun Z := - ∑ i, C (Z i) i
  map_zero' := by simp
  map_add' Z W := by simp [sum_add_distrib, add_comm]

omit [Fintype V] [Fintype K] in
private theorem negTrace_surjective {C : V →ₗ[K] (Fin n → K)} {S : Submodule K V}
    (hs : ¬ S ≤ C.ker) : Function.Surjective (negTrace C S) := by
  have hx : ∃ v : S, ∃ i, C v i ≠ 0 := by
    by_contra! hn
    apply hs
    intro v hv
    exact LinearMap.mem_ker.mpr (funext (hn ⟨v,hv⟩))
  obtain ⟨v,i,hi⟩ := hx
  intro t
  refine ⟨fun j => if j = i then (-t / C v i) • v else 0, ?_⟩
  change - ∑ j, C (↑(if j = i then (-t / C v i) • v else (0 : S))) j = t
  rw [sum_eq_single i]
  · simp [div_mul_cancel₀ _ hi]
  · intro j _ hji
    simp [hji]
  · simp

/-- The unrestricted sum with all columns in S. -/
theorem restricted_sum (hψ : ψ ≠ 0) (C : V →ₗ[K] (Fin n → K)) (S : Submodule K V) :
    (∑ Z : Fin n → V with columns K Z ≤ S, ψ (-∑ i, C (Z i) i)) =
    if S ≤ C.ker then (q ^ n) ^ finrank K S else 0 := by
  trans ∑ Z : Fin n → S, ψ.compAddMonoidHom (negTrace C S) Z
  · refine sum_bij' (fun Z hZ i => ⟨Z i, columns_le.mp (mem_filter.mp hZ).2 i⟩)
        (fun Z _ i => (Z i).val) (fun _ _ => mem_univ _) ?_ (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl)
    exact fun Z _ => mem_filter.mpr ⟨mem_univ _, columns_le.mpr (fun i => (Z i).property)⟩
  split_ifs with hs
  · have he (Z : Fin n → S) : negTrace C S Z = 0 := by
      change - ∑ i, C (Z i) i = 0
      rw [sum_eq_zero (fun i _ => congrFun (LinearMap.mem_ker.mp (hs (Z i).property)) i), neg_zero]
    simp only [AddChar.compAddMonoidHom_apply, he, AddChar.map_zero_eq_one, sum_const,
      card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_fin,
      Module.card_eq_pow_finrank (K := K) (V := S), Nat.cast_pow, ← pow_mul]
    rw [Nat.mul_comm]
  · apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro he
    apply hψ
    apply AddChar.ext
    intro t
    obtain ⟨Z,rfl⟩ := negTrace_surjective hs t
    exact DFunLike.congr_fun he Z

omit [Fintype K] in
/-- Rank-nullity for the restriction of the frequency to the column space. -/
theorem restricted_rank {W : Type*} [AddCommGroup W] [Module K W]
    (C : V →ₗ[K] W) (Y : Submodule K V) :
    finrank K (Y.map C) + finrank K (Y ⊓ C.ker : Submodule K V) = finrank K Y := by
  have h := (C.domRestrict Y).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq Y, Submodule.map_comap_eq, Submodule.range_subtype] at h
  simpa [inf_comm] using h

/-- The Fourier transform for a prescribed column space Y, before grouping Y
by rank. This applies to rectangular matrices of any dimensions. -/
theorem column_sum (hψ : ψ ≠ 0) (C : V →ₗ[K] (Fin n → K)) (Y : Submodule K V) :
    (∑ Z : Fin n → V with columns K Z = Y, ψ (-∑ i, C (Z i) i)) =
      value q (q ^ n) (finrank K (Y.map C)) (finrank K Y - finrank K (Y.map C)) := by
  trans ∑ S ∈ interval ⊥ Y, mobius q (finrank K Y - finrank K S) *
    (∑ Z : Fin n → V with columns K Z ≤ S, ψ (-∑ i, C (Z i) i))
  · simp_rw [sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun Z _ => ?_
    have h := congrArg (fun t => t * ψ (-∑ i, C (Z i) i)) (mobius_sum (columns K Z) Y).symm
    simpa only [sum_filter, sum_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] using h
  · simp_rw [restricted_sum hψ, mul_ite, mul_zero]
    rw [← sum_filter]
    have hi : ((interval ⊥ Y).filter fun S => S ≤ C.ker) = interval ⊥ (Y ⊓ C.ker) := by
      ext S
      simp [le_inf_iff]
    rw [hi]
    have hr := restricted_rank C Y
    rw [show finrank K Y - finrank K (Y.map C) = finrank K (Y ⊓ C.ker : Submodule K V)
      by omega]
    have h := subspace_binomial (bot_le : (⊥ : Submodule K V) ≤ Y ⊓ C.ker)
      (finrank K (Y.map C)) (q ^ n)
    rw [finrank_bot, Nat.sub_zero] at h
    rw [← h]
    refine sum_congr rfl fun S hs => ?_
    have hle := Submodule.finrank_mono (mem_interval.mp hs).2
    rw [Nat.sub_zero, show finrank K Y - finrank K S =
      finrank K (Y.map C) + (finrank K (Y ⊓ C.ker : Submodule K V) - finrank K S) by omega]

/-- Lemma 13.1 in column notation. The condition on Z says the associated
linear map is surjective. The sum in the character is the trace of C Z.
The product absorbs the factor q^(n*(j-k)) in (13.3). -/
theorem surjection_sum (hψ : ψ ≠ 0) (C : V →ₗ[K] (Fin n → K)) :
    let j := finrank K V
    let k := finrank K (LinearMap.range C)
    (∑ Z : Fin n → V with columns K Z = ⊤, ψ (-∑ i, C (Z i) i)) =
      (-1 : ℂ) ^ k * q ^ k.choose 2 * ∏ i ∈ range (j-k), (q ^ n - q ^ (k+i)) := by
  have hr : finrank K ((⊤ : Submodule K V).map C) = finrank K C.range := by
    rw [Submodule.map_top]
  simpa only [value, mobius_eq, hr, finrank_top] using column_sum hψ C ⊤

/-! ## Compression by column spaces -/

variable (B : V →ₗ[K] V →ₗ[K] K)

/-- Pair a vector with each column of u. -/
def frequency (u : Fin n → V) : V →ₗ[K] (Fin n → K) :=
  LinearMap.pi (fun i => B (u i))

/-- Restrict the first argument of B to X. -/
def pairMap (X : Submodule K V) : V →ₗ[K] Dual K X where
  toFun v := (B.flip v).domRestrict X
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [Fintype V] [Fintype K] in
theorem frequency_ker (u : Fin n → V) :
    (frequency B u).ker = (pairMap B (columns K u)).ker := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hv
    have h : columns K u ≤ (B.flip v).ker :=
      columns_le.mpr fun i => LinearMap.mem_ker.mpr (congrFun hv i)
    exact LinearMap.ext fun x => LinearMap.mem_ker.mp (h x.property)
  · intro hv
    exact funext fun i => DFunLike.congr_fun hv ⟨u i, columns_le.mp le_rfl i⟩

def pairingRank (X Y : Submodule K V) : ℕ := finrank K (Y.map (pairMap B X))

omit [Fintype K] in
theorem frequency_rank (u : Fin n → V) (Y : Submodule K V) :
    finrank K (Y.map (frequency B u)) = pairingRank B (columns K u) Y := by
  have h := restricted_rank (frequency B u) Y
  rw [frequency_ker] at h
  exact Nat.add_right_cancel (h.trans (restricted_rank (pairMap B (columns K u)) Y).symm)

omit [Fintype K] in
theorem pairingRank_le (X Y : Submodule K V) :
    pairingRank B X Y ≤ min (finrank K X) (finrank K Y) := by
  apply le_min
  · have h := (Y.map (pairMap B X)).finrank_le
    rwa [Subspace.dual_finrank_eq] at h
  · exact Submodule.finrank_map_le _ _

/-- All totally isotropic j-planes. -/
def planes (j : ℕ) : Finset (Submodule K V) :=
  (interval ⊥ ⊤).filter fun Y => finrank K Y = j ∧ ∀ x ∈ Y, ∀ y ∈ Y, B x y = 0

def stratum (n j : ℕ) : Finset (Fin n → V) :=
  univ.filter fun Z => columns K Z ∈ planes B j

def multiplicity (X : Submodule K V) (j k : ℕ) : ℕ :=
  ((planes B j).filter fun Y => pairingRank B X Y = k).card

/-- The compressed transform on a rank stratum for any weight depending
only on the column space. -/
theorem weighted_compression (hψ : ψ ≠ 0) (u : Fin n → V) (j : ℕ)
    (f : Submodule K V → ℂ) :
    (∑ Z ∈ stratum B n j, f (columns K Z) * ψ (-∑ i, B (u i) (Z i))) =
      ∑ Y ∈ planes B j, f Y *
        value q (q ^ n) (pairingRank B (columns K u) Y) (j - pairingRank B (columns K u) Y) := by
  rw [← sum_fiberwise_of_maps_to (s := stratum B n j) (t := planes B j) (g := columns K)
    (fun _ hz => (mem_filter.mp hz).2)]
  refine sum_congr rfl fun Y hY => ?_
  have he : ((stratum B n j).filter fun Z => columns K Z = Y) =
      univ.filter fun Z : Fin n → V => columns K Z = Y := by
    ext Z
    simp only [stratum, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => h.symm ▸ hY
  rw [he]
  have hs := column_sum hψ (frequency B u) Y
  rw [frequency_rank, (mem_filter.mp hY).2.1] at hs
  rw [← hs, mul_sum]
  exact sum_congr rfl fun Z hZ => by rw [(mem_filter.mp hZ).2]; rfl

/-- Formula (13.4) for a fixed representative. The common Fourier
normalization a can be taken to be q^(-dn/2). -/
theorem compression (hψ : ψ ≠ 0) (a : ℂ) (u : Fin n → V) (j : ℕ) :
    a * (∑ Z ∈ stratum B n j, ψ (-∑ i, B (u i) (Z i))) =
      a * ∑ k ∈ range (min (finrank K (columns K u)) j + 1),
        (multiplicity B (columns K u) j k : ℂ) * value q (q ^ n) k (j-k) := by
  have h := weighted_compression B hψ u j (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  congr 1
  have ht : ∀ Y ∈ planes B j, pairingRank B (columns K u) Y ∈
      range (min (finrank K (columns K u)) j + 1) := by
    intro Y hY
    rw [mem_range, Nat.lt_succ_iff, ← (mem_filter.mp hY).2.1]
    exact pairingRank_le B _ _
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun k _ => ?_
  unfold multiplicity
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun Y hY => by rw [(mem_filter.mp hY).2]

omit [Fintype K] in
/-- Detailed balance for any two strata on which the compressed rows are
constant. The symmetry of B makes the two iterated sums equal. -/
theorem detailed_balance (hB : ∀ u v, B u v = B v u) (ψ : AddChar K ℂ)
    (a : ℂ) {i j : ℕ} {c d : ℂ}
    (hc : ∀ u ∈ stratum B n i, a * (∑ v ∈ stratum B n j, ψ (-∑ l, B (u l) (v l))) = c)
    (hd : ∀ v ∈ stratum B n j, a * (∑ u ∈ stratum B n i, ψ (-∑ l, B (v l) (u l))) = d) :
    ((stratum B n i).card : ℂ) * c = ((stratum B n j).card : ℂ) * d := by
  rw [← nsmul_eq_mul, ← sum_const, ← nsmul_eq_mul, ← sum_const]
  rw [← sum_congr rfl hc, ← sum_congr rfl hd, ← mul_sum, ← mul_sum, sum_comm]
  exact congrArg (a * ·) (sum_congr rfl fun v _ => sum_congr rfl fun u _ =>
    congrArg (fun t => ψ (-t)) (sum_congr rfl fun l _ => hB (u l) (v l)))

end RamifiedSiegelSeries.FiniteFourier
