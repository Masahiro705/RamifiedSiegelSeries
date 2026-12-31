module

public import RamifiedSiegelSeries.InsertionWeights
public import Mathlib.Data.Finset.Sort

/-!
# Removing the top occupied label of a packed nonnegative tail

The fibre over a nonempty set S of positions is a Cartesian product.
It consists of an involution on S and a smaller tail on the complement.
Both subsets are indexed in increasing order.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.TailSplit
open Finset
open scoped Classical

variable {m n : ℕ} {c : Config n}

abbrev dom (n : ℕ) := domain (fun _ : Fin n => 0) n

def height (c : Config n) : ℕ := univ.sup fun i => c.b i + 1

theorem below (c : Config n) (i : Fin n) : c.b i < height c :=
  le_sup (f := fun j => c.b j + 1) (mem_univ i)

theorem label_lt (h : c ∈ dom n) (i : Fin n) : c.b i < n := by
  have h₁ := (mem_domain.mp h).tail
  rw [sum_boole, Nat.cast_id] at h₁
  have he : univ.filter (fun j => c.b j < n) = univ :=
    eq_of_subset_of_card_le (filter_subset _ _) (by simpa using h₁.ge)
  exact (mem_filter.mp (he.symm ▸ mem_univ i : i ∈ univ.filter (fun j => c.b j < n))).2

theorem depth_zero (h : c ∈ dom n) (i : Fin n) : c.x n i = 0 := by
  have := label_lt h i
  unfold Config.x
  omega

theorem height_le (h : c ∈ dom n) : height c ≤ n := Finset.sup_le fun i _ => label_lt h i

theorem label_used (h : c ∈ dom n) {l : ℕ} (hl : l < height c) : ∃ j, c.b j = l := by
  by_contra hno
  apply hl.not_ge
  apply Finset.sup_le
  intro i _
  by_cases hi : c.b i < l
  · exact hi
  rcases lt_or_eq_of_le (le_of_not_gt hi) with he|he
  · exact (hno ((mem_domain.mp h).packed i (label_lt h _) l he)).elim
  · exact (hno ⟨i, he.symm⟩).elim

def upper (c : Config n) := univ.filter fun i => ∀ j, c.b j ≤ c.b i

@[simp] theorem upper_mem (i : Fin n) : i ∈ upper c ↔ ∀ j, c.b j ≤ c.b i := by
  simp [upper]

theorem upper_ne (hn : 0 < n) (c : Config n) : (upper c).Nonempty := by
  obtain ⟨i,_,he⟩ := univ.exists_mem_eq_sup ⟨⟨0,hn⟩,mem_univ _⟩ c.b
  exact ⟨i,(upper_mem _).mpr (fun j => he ▸ le_sup (f := c.b) (mem_univ j))⟩

variable (S : Finset (Fin n))

abbrev ix := S.orderEmbOfFin rfl

@[simp] theorem ix_mem (i : Fin S.card) : ix S i ∈ S := orderEmbOfFin_mem _ _ _

@[simp] theorem ix_away (j : Fin Sᶜ.card) : ix Sᶜ j ∉ S := by
  exact mem_compl.mp (ix_mem _ _)

theorem ix_exists {i : Fin n} (hi : i ∈ S) : ∃ j, ix S j = i := by
  obtain ⟨j,hj⟩ := (S.orderIsoOfFin rfl).surjective ⟨i,hi⟩
  exact ⟨j,congrArg Subtype.val hj⟩

theorem cases_ix {P : Fin n → Prop} (a : ∀ i, P (ix S i)) (b : ∀ j, P (ix Sᶜ j)) (k : Fin n) :
    P k := by
  by_cases hk : k ∈ S
  · obtain ⟨i,rfl⟩ := ix_exists S hk
    exact a i
  obtain ⟨i,rfl⟩ := ix_exists Sᶜ (mem_compl.mpr hk)
  exact b i

theorem prod_ix {M : Type*} [CommMonoid M] (f : Fin n → M) :
    ∏ i, f i = (∏ i, f (ix S i)) * ∏ j, f (ix Sᶜ j) := by
  have he (T : Finset (Fin n)) : ∏ i, f (ix T i) = ∏ i ∈ T, f i :=
    ((T.orderIsoOfFin rfl).toEquiv.prod_comp (fun i => f i.val)).trans (prod_finset_coe f T)
  rw [he, he, prod_mul_prod_compl]

theorem sum_ix {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ i, f i = (∑ i, f (ix S i)) + ∑ j, f (ix Sᶜ j) := by
  have he (T : Finset (Fin n)) : ∑ i, f (ix T i) = ∑ i ∈ T, f i :=
    ((T.orderIsoOfFin rfl).toEquiv.sum_comp (fun i => f i.val)).trans (sum_finset_coe f T)
  rw [he, he, sum_add_sum_compl]

def place {α : Type*} (f : Fin S.card → α) (g : Fin Sᶜ.card → α) (i : Fin n) :=
  if h : i ∈ S then f ((S.orderIsoOfFin rfl).symm ⟨i,h⟩)
  else g ((Sᶜ.orderIsoOfFin rfl).symm ⟨i,mem_compl.mpr h⟩)

@[simp] theorem place_high {α : Type*} (f : Fin S.card → α) (g : Fin Sᶜ.card → α)
    (i : Fin S.card) : place S f g (ix S i) = f i := by
  rw [place,dite_eq_left (ix_mem _ _)]
  exact congrArg f ((S.orderIsoOfFin rfl).symm_apply_apply i)

@[simp] theorem place_low {α : Type*} (f : Fin S.card → α) (g : Fin Sᶜ.card → α)
    (i : Fin Sᶜ.card) : place S f g (ix Sᶜ i) = g i := by
  rw [place,dite_eq_right (ix_away _ _)]
  exact congrArg g ((Sᶜ.orderIsoOfFin rfl).symm_apply_apply i)

variable (s : Fin S.card → Fin S.card) (d : Config Sᶜ.card)

def assemble : Config n :=
  ⟨place S (fun i => ix S (s i)) (fun j => ix Sᶜ (d.s j)),
    place S (fun _ => height d) d.b⟩

@[simp] theorem hi_s (i : Fin S.card) : (assemble S s d).s (ix S i) = ix S (s i) :=
  by simp [assemble]
@[simp] theorem lo_s (j : Fin Sᶜ.card) : (assemble S s d).s (ix Sᶜ j) = ix Sᶜ (d.s j) :=
  by simp [assemble]
@[simp] theorem hi_b (i : Fin S.card) : (assemble S s d).b (ix S i) = height d :=
  by simp [assemble]
@[simp] theorem lo_b (j : Fin Sᶜ.card) : (assemble S s d).b (ix Sᶜ j) = d.b j :=
  by simp [assemble]

theorem assemble_le (k : Fin n) : (assemble S s d).b k ≤ height d := by
  revert k; refine cases_ix S ?_ ?_
  · simp
  intro j
  rw [lo_b]
  exact (below d _).le

theorem upper_assemble (hn : S.Nonempty) : upper (assemble S s d) = S := by
  ext k
  revert k; refine cases_ix S ?_ ?_
  · intro i
    rw [upper_mem,hi_b]
    exact iff_of_true (assemble_le S s d) (ix_mem _ _)
  intro j
  let i : Fin S.card := ⟨0,card_pos.mpr hn⟩
  rw [upper_mem, lo_b]
  exact iff_of_false (fun h => (below d j).not_ge ((hi_b S s d i).symm.trans_le (h _))) (ix_away _ _)

theorem complement_lt (hn : S.Nonempty) : Sᶜ.card < n := by
  have := card_pos.mpr hn
  have := card_le_univ S
  simp only [card_compl, Fintype.card_fin] at *
  omega

theorem assemble_mem (hn : S.Nonempty) (hs : Function.Involutive s) (hd : d ∈ dom Sᶜ.card) :
    assemble S s d ∈ dom n := by
  have he := mem_domain.mp hd
  have hl (i) : (assemble S s d).b i < n :=
    (assemble_le S s d i).trans_lt ((height_le hd).trans_lt (complement_lt S hn))
  have hz (i) : (assemble S s d).x n i = 0 := Nat.sub_eq_zero_of_le (hl i)
  refine mem_domain.mpr ⟨?_,?_,?_,?_,by simp [hz],by simp [hz]⟩
  · intro k
    revert k; refine cases_ix S ?_ ?_
    · intro i; simp [hs i]
    intro j; simp [he.invol j]
  · intro k
    revert k; refine cases_ix S ?_ ?_
    · simp
    intro j; simp [he.stable]
  · simp [hl]
  · intro i _ l h
    obtain ⟨j,hj⟩ := label_used hd (h.trans_le (assemble_le S s d i))
    exact ⟨ix Sᶜ j, (lo_b S s d j).trans hj⟩

theorem assemble_inj {s' : Fin S.card → Fin S.card} {d' : Config Sᶜ.card}
    (he : assemble S s d = assemble S s' d') : s = s' ∧ d = d' := by
  constructor
  · funext i
    have h := congrArg (fun c => c.s (ix S i)) he
    exact (ix S).injective (by simpa using h)
  apply Config.ext <;> funext j
  · have h := congrArg (fun c => c.s (ix Sᶜ j)) he
    exact (ix Sᶜ).injective (by simpa using h)
  have h := congrArg (fun c => c.b (ix Sᶜ j)) he
  simpa using h

theorem assemble_surj (hn : S.Nonempty) (hc : c ∈ dom n) (hS : upper c = S) :
    ∃ (s : Fin S.card → Fin S.card) (d : Config Sᶜ.card),
      Function.Involutive s ∧ d ∈ dom Sᶜ.card ∧ assemble S s d = c := by
  have he := mem_domain.mp hc
  obtain ⟨x,hx⟩ := hn
  let k := c.b x
  have hup : ∀ i, c.b i ≤ k := (upper_mem _).mp (hS.symm ▸ hx)
  have hiff (i) : i ∈ S ↔ c.b i = k := by
    rw [← hS, upper_mem]
    exact ⟨fun hi => le_antisymm (hup _) (hi x), fun hi j => (hup j).trans_eq hi.symm⟩
  have hhi (i) : c.b (ix S i) = k := (hiff _).mp (ix_mem _ _)
  have hlo (j) : c.b (ix Sᶜ j) < k :=
    lt_of_le_of_ne (hup _) (fun h => ix_away S j ((hiff _).mpr h))
  have hstable (i) : c.s i ∈ S ↔ i ∈ S := by rw [hiff, he.stable, ← hiff]
  choose s hs using fun i => ix_exists S ((hstable _).mpr (ix_mem S i))
  choose u hu using fun j => ix_exists Sᶜ
    (mem_compl.mpr (mt (hstable _).mp (ix_away S j)))
  let d : Config Sᶜ.card := ⟨u, fun j => c.b (ix Sᶜ j)⟩
  have hpacked (l) (hl : l < k) : ∃ j, d.b j = l := by
    obtain ⟨i,hi⟩ := he.packed x (label_lt hc x) l hl
    have hnot : i ∉ S := mt (hiff i).mp (hi.trans_lt hl).ne
    obtain ⟨j,hj⟩ := ix_exists Sᶜ (mem_compl.mpr hnot)
    exact ⟨j, (congrArg c.b hj).trans hi⟩
  have hk : k ≤ Sᶜ.card := by
    have hsub : range k ⊆ univ.image d.b := by
      intro l hl
      obtain ⟨j,hj⟩ := hpacked l (mem_range.mp hl)
      exact mem_image.mpr ⟨j,mem_univ _,hj⟩
    simpa using (card_le_card hsub).trans card_image_le
  have hd : height d = k := by
    refine le_antisymm (Finset.sup_le fun j _ => hlo j) (le_of_not_gt ?_)
    intro h
    obtain ⟨j,hj⟩ := hpacked _ h
    exact (below d j).ne hj
  refine ⟨s,d,?_,?_,?_⟩
  · intro i
    apply (ix S).injective
    rw [hs,hs,he.invol]
  · have hl (j) : d.b j < Sᶜ.card := (hlo j).trans_le hk
    have hz (j) : d.x Sᶜ.card j = 0 := Nat.sub_eq_zero_of_le (hl j)
    refine mem_domain.mpr ⟨?_,?_,?_,?_,by simp [hz],by simp [hz]⟩
    · intro j
      apply (ix Sᶜ).injective
      change ix Sᶜ (u (u j)) = _
      rw [hu,hu,he.invol]
    · intro j
      change c.b (ix Sᶜ (u j)) = c.b (ix Sᶜ j)
      rw [hu,he.stable]
    · simp [hl]
    · exact fun j _ l hl => hpacked l (hl.trans (hlo j))
  · apply Config.ext
    · apply funext
      refine cases_ix S ?_ ?_
      · intro i; rw [hi_s,hs]
      intro j; rw [lo_s]; exact hu j
    apply funext
    refine cases_ix S ?_ ?_
    · intro i; rw [hi_b,hd,hhi]
    intro j; exact lo_b S s d j

end RamifiedSiegelSeries.Insertion.TailSplit
