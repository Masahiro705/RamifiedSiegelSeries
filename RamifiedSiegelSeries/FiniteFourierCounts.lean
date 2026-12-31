module

public import RamifiedSiegelSeries.FiniteFourier
public import RamifiedSiegelSeries.CharacterExists
public import Mathlib.Tactic.LinearCombination

/-!
# Counting totally isotropic subspaces

For a totally isotropic subspace X, the sum of q·1_{B(v,v)=0} − 1 on Xᗮ
is independent of X. On a maximal isotropic m-plane in dimension 2m+1
the only isotropic vectors in Xᗮ are already in X, so the sum vanishes.
This gives the number of ways to extend each independent isotropic tuple
without choosing a Witt decomposition adapted to the tuple.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {m n r : ℕ}

/-- A split odd-dimensional orthogonal space. -/
structure SplitOdd (B : V →ₗ[K] V →ₗ[K] K) (m : ℕ) : Prop where
  odd : (2 : K) ≠ 0
  symm : ∀ v w, B v w = B w v
  perfect : Function.Surjective B.flip
  dim : finrank K V = 2*m+1
  split : ∃ X : Submodule K V, finrank K X = m ∧ ∀ v ∈ X, ∀ w ∈ X, B v w = 0

def Isotropic (B : V →ₗ[K] V →ₗ[K] K) (X : Submodule K V) : Prop :=
  ∀ v ∈ X, ∀ w ∈ X, B v w = 0

theorem mem_perp {X : Submodule K V} {v : V} :
    v ∈ (pairMap B X).ker ↔ ∀ x ∈ X, B x v = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h x hx => DFunLike.congr_fun h ⟨x,hx⟩,
    fun h => LinearMap.ext fun x => h x x.property⟩

theorem Isotropic.le_perp {X : Submodule K V} (h : Isotropic B X) :
    X ≤ (pairMap B X).ker :=
  fun v hv => mem_perp.mpr (fun x hx => h x hx v hv)

theorem Isotropic.extend {X : Submodule K V} (h : Isotropic B X)
    (hs : ∀ v w, B v w = B w v) {v : V} (hv : v ∈ (pairMap B X).ker) (h0 : B v v = 0) :
    Isotropic B (X ⊔ Submodule.span K {v}) := by
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hd
  simp [h a ha c hc, h0, mem_perp.mp hv a ha, hs v c, mem_perp.mp hv c hc]

variable [Fintype V]

theorem perp_dim (h : SplitOdd B m) (X : Submodule K V) :
    finrank K X + finrank K (pairMap B X).ker = 2*m+1 := by
  have he : Function.Surjective (pairMap B X) := by
    intro f
    obtain ⟨g,hg⟩ := LinearMap.exists_extend f
    obtain ⟨v,rfl⟩ := h.perfect g
    exact ⟨v,hg⟩
  have hr := (pairMap B X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr he, finrank_top, Subspace.dual_finrank_eq, h.dim] at hr
  exact hr

theorem isotropic_bound (h : SplitOdd B m) {X : Submodule K V} (hx : Isotropic B X) :
    finrank K X ≤ m := by
  have := perp_dim h X
  have := Submodule.finrank_mono hx.le_perp
  omega

theorem mem_planes {X : Submodule K V} :
    X ∈ planes B r ↔ finrank K X = r ∧ Isotropic B X := by
  simp [planes, Isotropic]

theorem mem_stratum {Z : Fin n → V} :
    Z ∈ stratum B n r ↔ finrank K (columns K Z) = r ∧ Isotropic B (columns K Z) := by
  simp [stratum, mem_planes]

variable [Fintype K]
local notation "q" => (Fintype.card K : ℂ)

private theorem card_space (S : Submodule K V) :
    ((univ.filter fun v => v ∈ S).card : ℂ) = q ^ finrank K S := by
  rw [← Fintype.card_subtype (fun v => v ∈ S)]
  exact_mod_cast (Module.card_eq_pow_finrank (K := K) (V := S))

private def centered (B : V →ₗ[K] V →ₗ[K] K) (v : V) : ℂ :=
  (if B v v = 0 then q else 0) - 1

set_option maxHeartbeats 600000 in
private theorem centered_vanish (h : SplitOdd B m) {X : Submodule K V} (hx : Isotropic B X)
    {v : V} (hv : v ∉ (pairMap B X).ker) :
    ∑ x : X, centered B (v+x) = 0 := by
  rw [mem_perp] at hv
  push Not at hv
  obtain ⟨u,hu,hne⟩ := hv
  let y : K → X := fun t => (t / (2 * B u v)) • (⟨u,hu⟩ : X)
  have hy (t : K) (x : X) :
      B (v+↑(y t+x)) (v+↑(y t+x)) = t + B (v+↑x) (v+↑x) := by
    have hh : t / (2 * B u v) * (2 * B u v) = t :=
      div_mul_cancel₀ _ (mul_ne_zero h.odd hne)
    simp only [y, Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hx u hu u hu,
      hx (x : V) x.property u hu, hx u hu (x : V) x.property, h.symm v u]
    linear_combination hh
  have ht (x : X) : ∑ t : K, centered B (v+↑(y t+x)) = 0 := by
    unfold centered
    simp_rw [hy, add_eq_zero_iff_eq_neg]
    simp [sum_sub_distrib]
  have hn : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  trans ∑ t : K, ∑ x : X, centered B (v+↑(y t+x))
  · have hs (t : K) : (∑ x : X, centered B (v+↑(y t+x))) =
        ∑ x : X, centered B (v+↑x) :=
      Fintype.sum_equiv (Equiv.addLeft (y t)) _ _ (fun x => rfl)
    simp_rw [hs]
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [sum_comm, sum_eq_zero fun x _ => ht x]

private theorem centered_perp (h : SplitOdd B m) {X : Submodule K V} (hx : Isotropic B X) :
    (∑ v : V with v ∈ (pairMap B X).ker, centered B v) = ∑ v : V, centered B v := by
  have he (v : V) : (∑ x : X, centered B (v+x)) =
      (Fintype.card X : ℂ) * (if v ∈ (pairMap B X).ker then centered B v else 0) := by
    split_ifs with hv
    · have ht (x : X) : centered B (v+x) = centered B v := by
        have hh := mem_perp.mp hv x x.property
        simp [centered, hh, h.symm v (x : V), hx (x : V) x.property x x.property]
      simp [ht]
    rw [centered_vanish h hx hv, mul_zero]
  have hn : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [sum_filter, mul_sum]
  simp_rw [← he]
  rw [sum_comm]
  have ht (x : X) : (∑ v : V, centered B (v+x)) = ∑ v : V, centered B v :=
    Equiv.sum_comp (Equiv.addRight (x : V)) (centered B)
  simp_rw [ht]
  rw [sum_const, card_univ, nsmul_eq_mul]

def nullPerp (B : V →ₗ[K] V →ₗ[K] K) (X : Submodule K V) : Finset V :=
  univ.filter fun v => v ∈ (pairMap B X).ker ∧ B v v = 0

private theorem centered_count (h : SplitOdd B m) {X : Submodule K V} (hx : Isotropic B X) :
    ((nullPerp B X).card : ℂ) * q - q ^ finrank K (pairMap B X).ker =
      ∑ v : V, centered B v := by
  rw [← centered_perp h hx]
  unfold centered
  rw [sum_sub_distrib, ← sum_filter, filter_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, card_space]
  rfl

/-- The number of isotropic vectors in the orthogonal complement of
a totally isotropic r-plane is q^(2m-r). -/
theorem nullPerp_card (h : SplitOdd B m) {X : Submodule K V} (hx : Isotropic B X) :
    ((nullPerp B X).card : ℂ) = q ^ (2*m - finrank K X) := by
  obtain ⟨Y,hy,hy'⟩ := h.split
  change Isotropic B Y at hy'
  have he : nullPerp B Y = univ.filter fun v => v ∈ Y := by
    ext v
    simp only [nullPerp, mem_filter, mem_univ, true_and]
    refine ⟨fun hv => ?_, fun hv => ⟨hy'.le_perp hv,hy' v hv v hv⟩⟩
    by_contra hn
    have hl := isotropic_bound h (hy'.extend h.symm hv.1 hv.2)
    rw [Submodule.finrank_sup_span_singleton hn] at hl
    omega
  have hc := (centered_count h hx).trans (centered_count h hy').symm
  have dx := perp_dim h X
  have dy := perp_dim h Y
  have hle := isotropic_bound h hx
  rw [he, card_space, hy, show finrank K (pairMap B Y).ker = m+1 by omega,
    show finrank K (pairMap B X).ker = 2*m - finrank K X + 1 by omega,
    pow_succ, pow_succ, sub_self] at hc
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (sub_eq_zero.mp hc)

/-- Proposition 10.2, surjection factor for an arbitrary bilinear form. -/
theorem stratum_card (B : V →ₗ[K] V →ₗ[K] K) (n r : ℕ) :
    ((stratum B n r).card : ℂ) =
      ((planes B r).card : ℂ) * ∏ a ∈ range r, (q ^ n - q ^ a) := by
  obtain ⟨ψ,_,hψ⟩ := Local.exists_addChar_separating (⊥ : AddSubgroup K)
    (z := 1) (by simp)
  have hn : ψ ≠ 0 := by intro e; apply hψ; rw [e]; rfl
  trans ∑ Z ∈ stratum B n r, (1 : ℂ)
  · rw [sum_const, nsmul_eq_mul, mul_one]
  rw [← sum_fiberwise_of_maps_to (s := stratum B n r) (t := planes B r) (g := columns K)
     (fun _ hz => (mem_filter.mp hz).2), ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun Y hy => ?_
  have he : ((stratum B n r).filter fun Z => columns K Z = Y) =
      univ.filter fun Z : Fin n → V => columns K Z = Y := by
    ext Z
    simp only [stratum, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => h.symm ▸ hy
  rw [he]
  have h0 : finrank K (Y.map (0 : V →ₗ[K] (Fin n → K))) = 0 := by
    rw [Submodule.map_zero, finrank_bot]
  simpa [value, mobius, h0, (mem_planes.mp hy).1, AddChar.map_zero_eq_one] using
    column_sum hn (0 : V →ₗ[K] (Fin n → K)) Y

omit [Fintype K] [Fintype V] in
theorem columns_cons (Z : Fin r → V) (v : V) :
    columns K (Fin.cons v Z : Fin (r+1) → V) =
      columns K Z ⊔ Submodule.span K {v} := by
  apply le_antisymm
  · rw [columns_le]
    intro i
    cases i using Fin.cases with
    | zero => exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    | succ i => exact Submodule.mem_sup_left (columns_le.mp (le_refl (columns K Z)) i)
  · apply sup_le
    · rw [columns_le]
      exact fun i => columns_le.mp le_rfl i.succ
    · rw [Submodule.span_singleton_le_iff_mem]
      exact columns_le.mp le_rfl 0

omit [Fintype K] [Fintype V] in
theorem columns_bound (Z : Fin r → V) : finrank K (columns K Z) ≤ r := by
  have h := finrank_range_le_card (R := K) Z
  rw [Fintype.card_fin] at h
  exact h

omit [Fintype K] in
theorem mem_stratum_cons (h : SplitOdd B m) (Z : Fin r → V) (v : V) :
    (Fin.cons v Z : Fin (r+1) → V) ∈ stratum B (r+1) (r+1) ↔
      Z ∈ stratum B r r ∧ v ∈ nullPerp B (columns K Z) ∧ v ∉ columns K Z := by
  rw [mem_stratum, columns_cons, mem_stratum]
  let X := columns K Z
  change finrank K (X ⊔ Submodule.span K {v} : Submodule K V) = _ ∧
    Isotropic B (X ⊔ Submodule.span K {v}) ↔ (finrank K X = _ ∧ Isotropic B X) ∧
    v ∈ nullPerp B X ∧ v ∉ X
  have hv : v ∈ X ⊔ Submodule.span K {v} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  have hx : X ≤ X ⊔ Submodule.span K {v} := le_sup_left
  constructor
  · rintro ⟨hr,hi⟩
    have hn : v ∉ X := by
      intro hc
      rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem v X).mpr hc)] at hr
      exact (Nat.ne_of_lt (Nat.lt_succ_of_le (columns_bound (K := K) Z))) hr
    rw [Submodule.finrank_sup_span_singleton hn] at hr
    exact ⟨⟨Nat.succ.inj hr, fun x ha y hb => hi x (hx ha) y (hx hb)⟩, mem_filter.mpr
      ⟨mem_univ _, mem_perp.mpr (fun x ha => hi x (hx ha) v hv), hi v hv v hv⟩, hn⟩
  · rintro ⟨⟨hr,hi⟩,hp,hn⟩
    obtain ⟨hk,h0⟩ := (mem_filter.mp hp).2
    exact ⟨by rw [Submodule.finrank_sup_span_singleton hn, hr], hi.extend h.symm hk h0⟩

private theorem extensions (h : SplitOdd B m) (Z : Fin r → V) :
    (∑ v : V, if (Fin.cons v Z : Fin (r+1) → V) ∈ stratum B (r+1) (r+1) then (1:ℂ) else 0) =
      if Z ∈ stratum B r r then q ^ (2*m-r) - q ^ r else 0 := by
  simp_rw [mem_stratum_cons h]
  split_ifs with hz
  · simp only [hz, true_and]
    obtain ⟨hr,hi⟩ := mem_stratum.mp hz
    have hs : (univ.filter fun v => v ∈ columns K Z) ⊆ nullPerp B (columns K Z) := by
      intro v hv
      obtain ⟨hh,hv⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hh,hi.le_perp hv,hi v hv v hv⟩
    have he : (univ.filter fun v => v ∈ nullPerp B (columns K Z) ∧ v ∉ columns K Z) =
        nullPerp B (columns K Z) \ univ.filter fun v => v ∈ columns K Z := by
      ext v
      simp
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset hs,
      Nat.cast_sub (card_le_card hs), nullPerp_card h hi, card_space, hr]
  · simp [hz]

theorem independent_count (h : SplitOdd B m) (r : ℕ) :
    ((stratum B r r).card : ℂ) = ∏ a ∈ range r, (q ^ (2*m-a) - q ^ a) := by
  induction r with
  | zero =>
    have h0 : stratum B 0 0 = univ := by
      ext Z
      rw [mem_stratum]
      have he : columns K Z = ⊥ := by
        simp [columns]
      rw [he]
      simp [Isotropic, Subsingleton.elim Z default]
    simp [h0]
  | succ r ih =>
    rw [prod_range_succ, ← ih]
    trans ∑ Z : Fin (r+1) → V, if Z ∈ stratum B (r+1) (r+1) then (1:ℂ) else 0
    · simp
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+1) => V)), Fintype.sum_prod_type,
      sum_comm]
    change (∑ Z : Fin r → V, ∑ v : V, if (Fin.cons v Z : Fin (r+1) → V) ∈
      stratum B (r+1) (r+1) then (1:ℂ) else 0) = _
    simp_rw [extensions h]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

/-- Proposition 10.2, the cardinality D_m(r) of the polar Grassmannian. -/
theorem planes_card (h : SplitOdd B m) (hr : r ≤ m) :
    ((planes B r).card : ℂ) =
      ∏ a ∈ range r, (q ^ (2*(m-a)) - 1) / (q ^ (r-a) - 1) := by
  have hn (a : ℕ) (ha : a ∈ range r) : q ^ r - q ^ a ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (pow_lt_pow_right₀ (Fintype.one_lt_card (α := K)) (mem_range.mp ha)).ne'
  apply mul_right_cancel₀ (prod_ne_zero_iff.mpr hn)
  rw [← stratum_card, independent_count h, ← prod_mul_distrib]
  refine prod_congr rfl fun a ha => ?_
  have hm := mem_range.mp ha
  have hq : q ^ (r-a) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (one_lt_pow₀ (Fintype.one_lt_card (α := K))
      (by omega : r-a ≠ 0)).ne'
  rw [show q ^ r - q ^ a = (q ^ (r-a) - 1) * q ^ a by
    rw [sub_mul, ← pow_add, Nat.sub_add_cancel hm.le, one_mul],
    ← mul_assoc, div_mul_cancel₀ _ hq, sub_mul, ← pow_add, one_mul,
    show 2*(m-a)+a = 2*m-a by omega]

/-- The rank-r stratum of the null cone. -/
theorem null_stratum_card (h : SplitOdd B m) (hr : r ≤ m) (n : ℕ) :
    ((stratum B n r).card : ℂ) =
      (∏ a ∈ range r, (q ^ (2*(m-a)) - 1) / (q ^ (r-a) - 1)) *
      ∏ a ∈ range r, (q ^ n - q ^ a) := by
  rw [stratum_card, planes_card h hr]

omit [Fintype K] in
/-- Symmetry of the pairing rank in (11.1). -/
theorem pairingRank_symm (hs : ∀ u v, B u v = B v u) (X Y : Submodule K V) :
    pairingRank B X Y = pairingRank B Y X := by
  let f := (pairMap B X).domRestrict Y
  have he : (pairMap B Y).domRestrict X = f.dualMap.comp (Module.evalEquiv K X).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact LinearMap.ext fun y => hs y x
  unfold pairingRank
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict, he,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.finrank_range_dualMap_eq_finrank_range]

omit [Fintype V] [Fintype K] in
theorem isotropic_columns_iff (Z : Fin n → V) :
    Isotropic B (columns K Z) ↔ ∀ i j, B (Z i) (Z j) = 0 := by
  have hz := columns_le.mp (le_refl (columns K Z))
  refine ⟨fun h i j => h _ (hz i) _ (hz j), fun h x hx y hy => ?_⟩
  have hi (i : Fin n) : columns K Z ≤ (B (Z i)).ker :=
    columns_le.mpr fun j => LinearMap.mem_ker.mpr (h i j)
  have hk : columns K Z ≤ (B.flip y).ker :=
    columns_le.mpr fun i => LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (hi i hy))
  exact LinearMap.mem_ker.mp (hk hx)

/-- The full zero-Gram set splits by column rank. -/
theorem null_cone_card (h : SplitOdd B m) (n : ℕ) :
    ((univ.filter fun Z : Fin n → V => ∀ i j, B (Z i) (Z j) = 0).card : ℂ) =
      ∑ r ∈ range (min m n + 1),
        (∏ a ∈ range r, (q ^ (2*(m-a)) - 1) / (q ^ (r-a) - 1)) *
        ∏ a ∈ range r, (q ^ n - q ^ a) := by
  let N := univ.filter fun Z : Fin n → V => ∀ i j, B (Z i) (Z j) = 0
  have ht : ∀ Z ∈ N, finrank K (columns K Z) ∈ range (min m n + 1) := by
    intro Z hz
    rw [mem_range, Nat.lt_succ_iff]
    exact le_min (isotropic_bound h ((isotropic_columns_iff Z).mpr (mem_filter.mp hz).2))
      (columns_bound Z)
  trans ∑ _Z ∈ N, (1:ℂ)
  · rw [sum_const, nsmul_eq_mul, mul_one]
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun r hr => ?_
  have he : (N.filter fun Z => finrank K (columns K Z) = r) = stratum B n r := by
    ext Z
    simp only [N, mem_filter, mem_univ, true_and, mem_stratum, isotropic_columns_iff, and_comm]
  rw [he, sum_const, nsmul_eq_mul, mul_one, null_stratum_card h
    ((Nat.le_of_lt_succ (mem_range.mp hr)).trans (min_le_left _ _))]

omit [Fintype K] in
/-- The possible index bounds in (11.2) for each actual pair of planes. -/
theorem pairing_bounds (h : SplitOdd B m) {i j : ℕ} {X Y : Submodule K V}
    (hX : X ∈ planes B i) (hY : Y ∈ planes B j) :
    let k := pairingRank B X Y
    let t := finrank K (X ⊓ Y : Submodule K V)
    k ≤ min i j ∧ i + j - k - m ≤ t ∧ t ≤ min (i-k) (j-k) := by
  obtain ⟨hi,hx⟩ := mem_planes.mp hX
  obtain ⟨hj,hy⟩ := mem_planes.mp hY
  subst i j
  let R := Y ⊓ (pairMap B X).ker
  have hr : pairingRank B X Y + finrank K R = finrank K Y := restricted_rank _ _
  have hr' : pairingRank B Y X + finrank K (X ⊓ (pairMap B Y).ker : Submodule K V) =
      finrank K X := restricted_rank _ _
  rw [← pairingRank_symm h.symm X Y] at hr'
  have he : X ⊓ R = X ⊓ Y := by
    rw [show R = _ from rfl, ← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hx.le_perp)]
  have hh : Isotropic B (X ⊔ R) := by
    intro a ha b hb
    obtain ⟨x,hx',y,hy',rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hb
    simp [hx x hx' s hs, hy y hy'.1 t ht.1, h.symm y s, mem_perp.mp ht.2 x hx',
      mem_perp.mp hy'.2 s hs]
  have hu := isotropic_bound h hh
  have hd := Submodule.finrank_sup_add_finrank_inf_eq X R
  rw [he] at hd
  have hl := Submodule.finrank_mono (inf_le_right : X ⊓ R ≤ R)
  rw [he] at hl
  have hl' := Submodule.finrank_mono
    (inf_le_inf_left X hy.le_perp : X ⊓ Y ≤ X ⊓ (pairMap B Y).ker)
  exact ⟨pairingRank_le B X Y, by omega, le_min (by omega) (by omega)⟩
end RamifiedSiegelSeries.FiniteFourier
