module

public import RamifiedSiegelSeries.FiniteFourierCounts

/-!
# Counting pairs of isotropic subspaces by adjoining columns

Fix X and append one independent vector v to an isotropic frame spanning Y.
Put D = Y + (X ∩ Yᗮ). This is totally isotropic. Among the permitted v,

* v in D increases the intersection dimension,
* v outside Dᗮ increases the pairing rank,
* the other choices preserve both indices.

Thus the counts from Proposition 10.2 give a recursion for all the refined
valencies of §11. The proof also gives independence of the representative
in §13 without extending an isometry.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {m i j n : ℕ} {X Y : Submodule K V}

private def joined (B : V →ₗ[K] V →ₗ[K] K) (X Y : Submodule K V) : Submodule K V :=
  Y ⊔ (X ⊓ (pairMap B Y).ker)

private theorem joined_iso (h : SplitOdd B m) (hx : Isotropic B X) (hy : Isotropic B Y) :
    Isotropic B (joined B X Y) := by
  intro a ha b hb
  obtain ⟨x,hx',y,hy',rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hb
  simp [hy x hx' s hs, hx y hy'.1 t ht.1, h.symm y s, mem_perp.mp ht.2 x hx',
    mem_perp.mp hy'.2 s hs]

private theorem mem_joined {v : V} (hy : Isotropic B Y) (hv : v ∈ (pairMap B Y).ker) :
    v ∈ joined B X Y ↔ v ∈ X ⊔ Y := by
  constructor
  · intro hv'
    obtain ⟨y,hy',x,hx,rfl⟩ := Submodule.mem_sup.mp hv'
    exact Submodule.mem_sup.mpr ⟨x,hx.1,y,hy',add_comm _ _⟩
  · intro hv'
    obtain ⟨x,hx,y,hy',rfl⟩ := Submodule.mem_sup.mp hv'
    have ht := (pairMap B Y).ker.sub_mem hv (hy.le_perp hy')
    rw [add_sub_cancel_right] at ht
    exact Submodule.mem_sup.mpr ⟨y,hy',x,⟨hx,ht⟩,add_comm _ _⟩

variable [Fintype V]

private theorem joined_dim (h : SplitOdd B m) (X : Submodule K V) (hy : Isotropic B Y) :
    finrank K (joined B X Y) = finrank K X + finrank K Y - pairingRank B X Y -
      finrank K (X ⊓ Y : Submodule K V) := by
  have hr : pairingRank B Y X + finrank K (X ⊓ (pairMap B Y).ker : Submodule K V) =
      finrank K X := restricted_rank _ _
  rw [pairingRank_symm h.symm Y X] at hr
  have ht := Submodule.finrank_sup_add_finrank_inf_eq Y (X ⊓ (pairMap B Y).ker)
  rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hy.le_perp), inf_comm Y X] at ht
  unfold joined
  omega

private theorem inter_extend (X : Submodule K V) (hy : Isotropic B Y) {v : V}
    (hv : v ∈ (pairMap B Y).ker) (hn : v ∉ Y) :
    finrank K (X ⊓ (Y ⊔ Submodule.span K {v}) : Submodule K V) =
      if v ∈ joined B X Y then finrank K (X ⊓ Y : Submodule K V) + 1
      else finrank K (X ⊓ Y : Submodule K V) := by
  have ht := Submodule.finrank_sup_add_finrank_inf_eq X (Y ⊔ Submodule.span K {v})
  rw [← sup_assoc, Submodule.finrank_sup_span_singleton hn] at ht
  have hs := Submodule.finrank_sup_add_finrank_inf_eq X Y
  split_ifs with he
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ((mem_joined hy hv).mp he))] at ht
    omega
  · rw [Submodule.finrank_sup_span_singleton (mt (mem_joined hy hv).mpr he)] at ht
    omega

private theorem rank_extend (h : SplitOdd B m) (X : Submodule K V) {v : V}
    (hv : v ∈ (pairMap B Y).ker) :
    pairingRank B X (Y ⊔ Submodule.span K {v}) =
      if v ∈ (pairMap B (joined B X Y)).ker then pairingRank B X Y
      else pairingRank B X Y + 1 := by
  let Y' := Y ⊔ Submodule.span K {v}
  let A := X ⊓ (pairMap B Y).ker
  let A' := X ⊓ (pairMap B Y').ker
  have hl : A' ≤ A := fun x hx => ⟨hx.1, mem_perp.mpr
    fun y hy => mem_perp.mp hx.2 y (Submodule.mem_sup_left hy)⟩
  have he : A ≤ A' ↔ v ∈ (pairMap B (joined B X Y)).ker := by
    constructor
    · intro ha
      apply mem_perp.mpr
      intro u hu
      obtain ⟨y,hy,x,hx,rfl⟩ := Submodule.mem_sup.mp hu
      have hh := mem_perp.mp (ha hx).2 v
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      rw [map_add, LinearMap.add_apply, mem_perp.mp hv y hy, h.symm x v, hh, add_zero]
    · intro hv' x hx
      refine ⟨hx.1, mem_perp.mpr ?_⟩
      intro u hu
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hh := mem_perp.mp hv' x (Submodule.mem_sup_right hx)
      simp [mem_perp.mp hx.2 y hy, h.symm v x, hh]
  have hr : pairingRank B Y X + finrank K A = finrank K X := restricted_rank _ _
  have hr' : pairingRank B Y' X + finrank K A' = finrank K X := restricted_rank _ _
  rw [pairingRank_symm h.symm Y X] at hr
  rw [pairingRank_symm h.symm Y' X] at hr'
  change pairingRank B X Y' = _
  split_ifs with hp
  · rw [le_antisymm hl (he.mpr hp)] at hr'
    omega
  · have ht := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hl (mt he.mp hp))
    have hh : pairingRank B X Y' ≤ pairingRank B X Y + 1 := by
      unfold pairingRank Y'
      rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
      by_cases hc : pairMap B X v ∈ Y.map (pairMap B X)
      · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hc)]
        exact Nat.le_succ _
      rw [Submodule.finrank_sup_span_singleton hc]
    omega

/-- One extension of a j-frame, acting on a test function of (k,t). -/
def step (q : ℂ) (m i j : ℕ) (f : ℕ → ℕ → ℂ) (k t : ℕ) : ℂ :=
  let d := i+j-k-t
  q ^ (2*m-j) * f (k+1) t +
  q ^ (2*m-d) * (f k t - f (k+1) t) +
  q ^ d * (f k (t+1) - f k t) - q ^ j * f k (t+1)

/-- Iterate the extension rule, starting with the empty frame. -/
noncomputable def frameSum (q : ℂ) (m i : ℕ) : ℕ → (ℕ → ℕ → ℂ) → ℂ
  | 0, f => f 0 0
  | j+1, f => frameSum q m i j (step q m i j f)

def pairWeight (B : V →ₗ[K] V →ₗ[K] K) (X Y : Submodule K V)
    (f : ℕ → ℕ → ℂ) : ℂ :=
  f (pairingRank B X Y) (finrank K (X ⊓ Y : Submodule K V))

private theorem extension_weight (h : SplitOdd B m) (hx : Isotropic B X) (hy : Isotropic B Y)
    (f : ℕ → ℕ → ℂ) (v : V) :
    let D := joined B X Y
    let k := pairingRank B X Y
    let t := finrank K (X ⊓ Y : Submodule K V)
    (if v ∈ nullPerp B Y ∧ v ∉ Y then
      pairWeight B X (Y ⊔ Submodule.span K {v}) f else 0) =
    (if v ∈ nullPerp B Y then f (k+1) t else 0) +
    (if v ∈ nullPerp B D then f k t - f (k+1) t else 0) +
    (if v ∈ D then f k (t+1) - f k t else 0) -
    (if v ∈ Y then f k (t+1) else 0) := by
  let D := joined B X Y
  have hD := joined_iso h hx hy
  have hd : v ∈ D → v ∈ nullPerp B D := fun hv =>
    mem_filter.mpr ⟨mem_univ _, hD.le_perp hv, hD v hv v hv⟩
  have hdy : v ∈ nullPerp B D → v ∈ nullPerp B Y := by
    intro hv
    obtain ⟨hp,h0⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,mem_perp.mpr
      (fun y hy' => mem_perp.mp hp y (Submodule.mem_sup_left hy')),h0⟩
  have hyD : v ∈ Y → v ∈ D := fun hv => Submodule.mem_sup_left hv
  dsimp only
  by_cases hv : v ∈ Y
  · have hc := hd (hyD hv)
    rw [ite_eq_right (fun he => he.2 hv), ite_eq_left (hdy hc), ite_eq_left hc,
      ite_eq_left (hyD hv), ite_eq_left hv]
    ring
  by_cases ha : v ∈ nullPerp B Y
  · obtain ⟨hp,h0⟩ := (mem_filter.mp ha).2
    rw [ite_eq_left ⟨ha,hv⟩, pairWeight, inter_extend X hy hp hv, rank_extend h X hp,
      ite_eq_left ha, ite_eq_right hv]
    by_cases hb : v ∈ nullPerp B D
    · rw [ite_eq_left hb, ite_eq_left (mem_filter.mp hb).2.1]
      split_ifs <;> ring
    · have hn : v ∉ (pairMap B D).ker := fun h' => hb (mem_filter.mpr ⟨mem_univ _,h',h0⟩)
      rw [ite_eq_right hb, ite_eq_right hn, ite_eq_right (mt hd hb), ite_eq_right (mt hd hb)]
      ring
  · have hb := mt hdy ha
    rw [ite_eq_right (fun he => ha he.1), ite_eq_right ha, ite_eq_right hb, ite_eq_right (mt hd hb), ite_eq_right hv]
    ring

variable [Fintype K]
local notation "q" => (Fintype.card K : ℂ)

private theorem sum_mem (S : Submodule K V) (c : ℂ) :
    (∑ v : V, if v ∈ S then c else 0) = q ^ finrank K S * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype (fun v => v ∈ S)]
  congr 1
  exact_mod_cast (Module.card_eq_pow_finrank (K := K) (V := S))

private theorem sum_null (h : SplitOdd B m) {X : Submodule K V} (hx : Isotropic B X)
    (c : ℂ) : (∑ v : V, if v ∈ nullPerp B X then c else 0) =
      q ^ (2*m - finrank K X) * c := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, nullPerp_card h hx]

private theorem extension_sum (h : SplitOdd B m) (hx : Isotropic B X) (hy : Isotropic B Y)
    (f : ℕ → ℕ → ℂ) :
    (∑ v : V, if v ∈ nullPerp B Y ∧ v ∉ Y then
      pairWeight B X (Y ⊔ Submodule.span K {v}) f else 0) =
    pairWeight B X Y (step q m (finrank K X) (finrank K Y) f) := by
  simp_rw [extension_weight h hx hy f]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_null h hy,
    sum_null h (joined_iso h hx hy), sum_mem, sum_mem, joined_dim h X hy]
  rfl

private theorem frame_extension (h : SplitOdd B m) (hx : Isotropic B X)
    (f : ℕ → ℕ → ℂ) (Z : Fin j → V) :
    (∑ v : V, if (Fin.cons v Z : Fin (j+1) → V) ∈ stratum B (j+1) (j+1) then
      pairWeight B X (columns K (Fin.cons v Z : Fin (j+1) → V)) f else 0) =
    if Z ∈ stratum B j j then
      pairWeight B X (columns K Z) (step q m (finrank K X) j f) else 0 := by
  simp_rw [mem_stratum_cons h, columns_cons]
  split_ifs with hz
  · simp only [hz, true_and]
    obtain ⟨hd,hy⟩ := mem_stratum.mp hz
    rw [extension_sum h hx hy, hd]
  simp [hz]

theorem frameSum_eq (h : SplitOdd B m) (hx : Isotropic B X) (j : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ Z ∈ stratum B j j, pairWeight B X (columns K Z) f) =
      frameSum q m (finrank K X) j f := by
  induction j generalizing f with
  | zero =>
    have he : columns K (default : Fin 0 → V) = ⊥ := by simp [columns]
    have hz : (default : Fin 0 → V) ∈ stratum B 0 0 := by
      rw [mem_stratum, he]
      simp [Isotropic]
    have hk : pairingRank B X ⊥ = 0 := by
      rw [pairingRank, Submodule.map_bot, finrank_bot]
    rw [show stratum B 0 0 = {default} by
      ext z; rw [Subsingleton.elim z default]; simp [hz]]
    rw [sum_singleton, he, pairWeight, hk, inf_bot_eq, finrank_bot, frameSum]
  | succ j ih =>
    rw [frameSum, ← ih]
    trans ∑ Z : Fin (j+1) → V, if Z ∈ stratum B (j+1) (j+1) then
      pairWeight B X (columns K Z) f else 0
    · rw [sum_ite_mem, univ_inter]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => V)), Fintype.sum_prod_type,
      sum_comm, ← univ_inter (stratum B j j), ← sum_ite_mem]
    exact sum_congr rfl fun Z _ => frame_extension h hx f Z

theorem weighted_stratum (B : V →ₗ[K] V →ₗ[K] K) (n j : ℕ) (f : Submodule K V → ℂ) :
    (∑ Z ∈ stratum B n j, f (columns K Z)) =
      (∑ Y ∈ planes B j, f Y) * ∏ a ∈ range j, (q ^ n - q ^ a) := by
  obtain ⟨ψ,_,hψ⟩ := Local.exists_addChar_separating (⊥ : AddSubgroup K)
    (z := 1) (by simp)
  have hn : ψ ≠ 0 := by intro e; apply hψ; rw [e]; rfl
  have hr (Y : Submodule K V) : pairingRank B (columns K (0 : Fin n → V)) Y = 0 := by
    have hf : frequency B (0 : Fin n → V) = 0 := by
      apply LinearMap.ext
      intro x
      funext a
      change B 0 x = 0
      simp
    rw [← frequency_rank, hf, Submodule.map_zero, finrank_bot]
  have hw := weighted_compression B hn (0 : Fin n → V) j f
  simp_rw [hr] at hw
  simpa [value, mobius, AddChar.map_zero_eq_one, sum_mul] using hw

/-- Sum of a function of (k,t) over all isotropic j-planes Y with X fixed.
The right side depends only on the dimensions and the field cardinal. -/
def pairSum (Q : ℂ) (m i j : ℕ) (f : ℕ → ℕ → ℂ) : ℂ :=
  frameSum Q m i j f / ∏ a ∈ range j, (Q ^ j - Q ^ a)

theorem pairSum_eq (h : SplitOdd B m) (hx : Isotropic B X) (j : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ Y ∈ planes B j, pairWeight B X Y f) = pairSum q m (finrank K X) j f := by
  have hn : (∏ a ∈ range j, (q ^ j - q ^ a)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr ?_
    exact_mod_cast (pow_lt_pow_right₀ (Fintype.one_lt_card (α := K)) (mem_range.mp ha)).ne'
  rw [pairSum, eq_div_iff hn, ← frameSum_eq h hx]
  exact (weighted_stratum B j j (fun Y => pairWeight B X Y f)).symm

/-- Refined valencies M_{i,j,k;t}, computed recursively. -/
theorem refined_multiplicity (h : SplitOdd B m) (hx : X ∈ planes B i) (j k t : ℕ) :
    (((planes B j).filter fun Y => pairingRank B X Y = k ∧
      finrank K (X ⊓ Y : Submodule K V) = t).card : ℂ) =
      pairSum q m i j (fun a b => if a = k ∧ b = t then 1 else 0) := by
  obtain ⟨hi,hi'⟩ := mem_planes.mp hx
  rw [← hi, ← pairSum_eq h hi']
  exact (sum_boole _ _).symm

theorem multiplicity_eq (h : SplitOdd B m) (hx : X ∈ planes B i) (j k : ℕ) :
    (multiplicity B X j k : ℂ) =
      pairSum q m i j (fun a _ => if a = k then 1 else 0) := by
  obtain ⟨hi,hi'⟩ := mem_planes.mp hx
  rw [← hi, ← pairSum_eq h hi']
  exact (sum_boole _ _).symm

/-- The rank matrix computed using only the dimensions and field size.
The overall Fourier factor is a. -/
def entry (Q a : ℂ) (m n i j : ℕ) : ℂ :=
  a * ∑ k ∈ range (min i j + 1),
    pairSum Q m i j (fun b _ => if b = k then 1 else 0) *
      value Q (Q ^ n) k (j-k)

/-- Formula (13.4), independent of the representative u. -/
theorem rank_compression (h : SplitOdd B m) {ψ : AddChar K ℂ} (hψ : ψ ≠ 0)
    (a : ℂ) {u : Fin n → V} (hu : u ∈ stratum B n i) (j : ℕ) :
    a * (∑ Z ∈ stratum B n j, ψ (-∑ l, B (u l) (Z l))) = entry q a m n i j := by
  rw [compression B hψ, (mem_stratum.mp hu).1, entry]
  simp_rw [multiplicity_eq h (mem_filter.mp hu).2]

/-- The rank matrix is symmetric after weighting its rows by the sizes
of the rank strata. No orbit or constancy hypothesis is needed. -/
theorem rank_balance (h : SplitOdd B m) (a : ℂ) (n i j : ℕ) :
    ((stratum B n i).card : ℂ) * entry q a m n i j =
    ((stratum B n j).card : ℂ) * entry q a m n j i := by
  obtain ⟨ψ,_,hψ⟩ := Local.exists_addChar_separating (⊥ : AddSubgroup K)
    (z := 1) (by simp)
  have hn : ψ ≠ 0 := by intro e; apply hψ; rw [e]; rfl
  exact detailed_balance B h.symm ψ a
    (fun _ hu => rank_compression h hn a hu j)
    (fun _ hv => rank_compression h hn a hv i)

/-- Reciprocity under interchanging X and Y, for every function of both
relative-position invariants. -/
theorem pair_reciprocity (h : SplitOdd B m) (i j : ℕ) (f : ℕ → ℕ → ℂ) :
    ((planes B i).card : ℂ) * pairSum q m i j f =
    ((planes B j).card : ℂ) * pairSum q m j i f := by
  have he (i j : ℕ) : ((planes B i).card : ℂ) * pairSum q m i j f =
      ∑ X ∈ planes B i, ∑ Y ∈ planes B j, pairWeight B X Y f := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun X hx => ?_
    rw [pairSum_eq h (mem_planes.mp hx).2, (mem_planes.mp hx).1]
  rw [he, he, sum_comm]
  refine sum_congr rfl fun Y _ => sum_congr rfl fun X _ => ?_
  rw [pairWeight, pairWeight, pairingRank_symm h.symm X Y, inf_comm]

/-! ## Realizing all admissible pairs -/

private theorem nullPerp_card_nat (h : SplitOdd B m) (hy : Isotropic B Y) :
    (nullPerp B Y).card = Fintype.card K ^ (2*m-finrank K Y) := by
  exact_mod_cast nullPerp_card h hy

private theorem adjoin_outside (h : SplitOdd B m) (hx : Isotropic B X) (hy : Isotropic B Y)
    (hd : finrank K Y < finrank K (joined B X Y)) :
    ∃ v ∈ nullPerp B Y, v ∉ (pairMap B (joined B X Y)).ker := by
  have hh := joined_iso h hx hy
  have hu := isotropic_bound h hh
  have hc : (nullPerp B (joined B X Y)).card < (nullPerp B Y).card := by
    rw [nullPerp_card_nat h hh, nullPerp_card_nat h hy]
    exact pow_lt_pow_right₀ Fintype.one_lt_card (by omega)
  obtain ⟨v,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨v,hv,fun h' => hv' (mem_filter.mpr ⟨mem_univ _, h', (mem_filter.mp hv).2.2⟩)⟩

private theorem adjoin_inside (h : SplitOdd B m) (hy : Isotropic B Y) (hu : finrank K Y < m) :
    ∃ v ∈ nullPerp B Y, v ∉ Y := by
  have hc : (univ.filter fun v => v ∈ Y).card < (nullPerp B Y).card := by
    rw [nullPerp_card_nat h hy, ← Fintype.card_subtype (fun v => v ∈ Y)]
    have he := Module.card_eq_pow_finrank (K := K) (V := Y)
    exact he.trans_lt (pow_lt_pow_right₀ Fintype.one_lt_card (by omega))
  obtain ⟨v,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨v,hv,fun hv'' => hv' (mem_filter.mpr ⟨mem_univ _,hv''⟩)⟩

omit [Fintype K] in
private theorem extension_indices (h : SplitOdd B m) (X : Submodule K V) (hy : Y ∈ planes B j)
    {v : V} (hv : v ∈ nullPerp B Y) (hn : v ∉ Y) :
    ∃ Z ∈ planes B (j+1), pairingRank B X Z =
      (if v ∈ (pairMap B (joined B X Y)).ker then pairingRank B X Y else pairingRank B X Y + 1) ∧
      finrank K (X ⊓ Z : Submodule K V) =
      (if v ∈ joined B X Y then finrank K (X ⊓ Y : Submodule K V) + 1
        else finrank K (X ⊓ Y : Submodule K V)) := by
  obtain ⟨hr,hi⟩ := mem_planes.mp hy
  obtain ⟨hp,h0⟩ := (mem_filter.mp hv).2
  exact ⟨Y ⊔ Submodule.span K {v},
    mem_planes.mpr ⟨by rw [Submodule.finrank_sup_span_singleton hn, hr],
      hi.extend h.symm hp h0⟩, rank_extend h X hp, inter_extend X hi hp hn⟩

/-- Sufficiency in (11.2). First grow the part outside X orthogonal
to X, then the intersection, then the nonzero pairing rank. -/
theorem pairing_realize (h : SplitOdd B m) (hx : X ∈ planes B i) {k t : ℕ}
    (hk : k ≤ min i j) (hl : i+j-k-m ≤ t) (ht : t ≤ min (i-k) (j-k)) :
    ∃ Y ∈ planes B j, pairingRank B X Y = k ∧ finrank K (X ⊓ Y : Submodule K V) = t := by
  obtain ⟨hi,hX⟩ := mem_planes.mp hx
  induction j generalizing k t with
  | zero =>
    have hb : Isotropic B ⊥ := by simp [Isotropic]
    refine ⟨⊥,mem_planes.mpr ⟨finrank_bot _ _,hb⟩,?_,?_⟩
    · rw [pairingRank, Submodule.map_bot, finrank_bot]
      omega
    · rw [inf_bot_eq, finrank_bot]
      omega
  | succ j ih =>
    cases k with
    | succ k =>
      obtain ⟨Y,hy,hk',ht'⟩ := ih (k := k) (t := t) (by omega) (by omega) (by omega)
      obtain ⟨hj,hY⟩ := mem_planes.mp hy
      have hd := joined_dim h X hY
      have hh := joined_iso h hX hY
      obtain ⟨v,hv,hn⟩ := adjoin_outside h hX hY (by omega)
      have hD : v ∉ joined B X Y := fun hv' => hn (hh.le_perp hv')
      have hn' : v ∉ Y := fun hv' => hD (Submodule.mem_sup_left hv')
      obtain ⟨Z,hz,hz₁,hz₂⟩ := extension_indices h X hy hv hn'
      rw [ite_eq_right hn, hk'] at hz₁
      rw [ite_eq_right hD, ht'] at hz₂
      exact ⟨Z,hz,hz₁,hz₂⟩
    | zero =>
      cases t with
      | succ t =>
        obtain ⟨Y,hy,hk',ht'⟩ := ih (k := 0) (t := t) (by omega) (by omega) (by omega)
        obtain ⟨hj,hY⟩ := mem_planes.mp hy
        have hd := joined_dim h X hY
        have hh := joined_iso h hX hY
        have he : ¬ joined B X Y ≤ Y := fun hn => by
          have := Submodule.finrank_mono hn
          omega
        obtain ⟨v,hv,hn⟩ := Set.not_subset.mp he
        change v ∈ joined B X Y at hv
        have hp := hh.le_perp hv
        have hy' : v ∈ nullPerp B Y := mem_filter.mpr ⟨mem_univ _,
          mem_perp.mpr (fun y hy' => mem_perp.mp hp y (Submodule.mem_sup_left hy')), hh v hv v hv⟩
        obtain ⟨Z,hz,hz₁,hz₂⟩ := extension_indices h X hy hy' hn
        rw [ite_eq_left hp, hk'] at hz₁
        rw [ite_eq_left hv, ht'] at hz₂
        exact ⟨Z,hz,hz₁,hz₂⟩
      | zero =>
        obtain ⟨Y,hy,hk',ht'⟩ := ih (k := 0) (t := 0) (by omega) (by omega) (by omega)
        obtain ⟨hj,hY⟩ := mem_planes.mp hy
        have hd := joined_dim h X hY
        have hh := joined_iso h hX hY
        obtain ⟨v,hv,hn⟩ := adjoin_inside h hh (by omega)
        obtain ⟨hp,h0⟩ := (mem_filter.mp hv).2
        have hy' : v ∈ nullPerp B Y := mem_filter.mpr ⟨mem_univ _,
          mem_perp.mpr (fun y hy' => mem_perp.mp hp y (Submodule.mem_sup_left hy')), h0⟩
        have hn' : v ∉ Y := fun hv' => hn (Submodule.mem_sup_left hv')
        obtain ⟨Z,hz,hz₁,hz₂⟩ := extension_indices h X hy hy' hn'
        rw [ite_eq_left hp, hk'] at hz₁
        rw [ite_eq_right hn, ht'] at hz₂
        exact ⟨Z,hz,hz₁,hz₂⟩

theorem pairing_exists_iff (h : SplitOdd B m) (hx : X ∈ planes B i) (j k t : ℕ) :
    (∃ Y ∈ planes B j, pairingRank B X Y = k ∧ finrank K (X ⊓ Y : Submodule K V) = t) ↔
      k ≤ min i j ∧ i+j-k-m ≤ t ∧ t ≤ min (i-k) (j-k) := by
  constructor
  · rintro ⟨Y,hy,rfl,rfl⟩
    exact pairing_bounds h hx hy
  · rintro ⟨hk,hl,ht⟩
    exact pairing_realize h hx hk hl ht

end RamifiedSiegelSeries.FiniteFourier
