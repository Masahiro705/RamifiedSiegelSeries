module

public import RamifiedSiegelSeries.SwapScalar
public import RamifiedSiegelSeries.SwapPair

/-! # Sorting the input after a one-step descent -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Swap.Window
open Finset Kind

variable {n : ℕ} (w : Window n) (p : Params) {t : ℕ} {c : Config n} {i j : Fin n}

open scoped Classical

private theorem partner (h : Admissible w.H t c) (hn : c.s w.a ≠ w.b) :
    (w.conj c).s w.a ≠ w.b ∧
    w.kind (w.conj c) t w.a = w.kind c t w.b ∧
    w.kind (w.conj c) t w.b = w.kind c t w.a := by
  have hb : c.s w.b ≠ w.a := fun he ↦ hn (by rw [← he,h.invol])
  have h1 := w.kind_conj (t := t) (c := c) (i := w.a)
    (by unfold out; tauto)
  have h2 := w.kind_conj (t := t) (c := c) (i := w.b)
    (by unfold out; tauto)
  have hh : (w.conj c).s (w.τ w.b) ≠ w.τ w.a := by rw [cs]; exact w.τ.injective.ne hb
  simpa only [τa,τb] using And.intro hh (And.intro h2 h1)

private theorem both (h : w.kind c t w.a = stay ∧ w.kind c t w.b = stay) :
    w.special c t := by
  have he (i : Fin n) (hi : w.kind c t i = stay) : c.x t i = w.e+1 ∧ c.s i = i := by
    unfold kind at hi
    split_ifs at hi; exact ⟨by omega,by assumption⟩
  obtain ⟨l,m⟩ := he _ h.1
  obtain ⟨r,s⟩ := he _ h.2
  exact ⟨l,r,.inl ⟨m,s⟩⟩

private theorem regular (hz : p.z ≠ 0) (h : Admissible w.H t c) (hn : c.s w.a ≠ w.b)
    (ho : Ahead (w.kind c t w.a) (w.kind c t w.b)) :
    w.term p false c t + w.term p false (w.conj c) t =
      w.term p true c t + w.term p true (w.conj c) t := by
  obtain ⟨_,ha,hb⟩ := w.partner h hn
  have he : w.bulk p (w.conj c) t = p.q * w.bulk p c t := by
    unfold bulk
    rw [w.points_conj p h hn,w.columns_conj p c t,
      show (∏ i, ∏ j, pair p (w.conj c) t i j) = p.q * (∏ i, ∏ j, pair p c t i j) from
        w.pairs_conj p h ho hn]
    ring
  simp only [term,ha,hb,he]
  have hh := congrArg (fun x ↦ w.bulk p c t * x) (w.scalar_order p hz ho)
  simpa only [mul_add,mul_assoc,mul_left_comm,mul_comm] using hh

private theorem critical (hz : p.z ≠ 0) (hg : (p.g ^ 2)^2 = 1) (hu : ∀ i, w.u i ^ 2 = 1)
    (h : Admissible w.H t c) (hs : w.special c t) (ha : c.s w.a = w.a) :
    w.term p false c t + w.term p false (w.flip c) t =
      w.term p true c t + w.term p true (w.flip c) t := by
  have hb := (hs.2.2.resolve_right (fun he ↦ w.ne (ha.symm.trans he.1))).2
  have he : w.bulk p (w.flip c) t = (1 - p.q⁻¹) * p.q⁻¹ * p.g^2 * w.bulk p c t := by
    unfold bulk
    rw [w.points_flip p h hs ha,w.columns_flip p c t,
      show (∏ i, ∏ j, pair p (w.flip c) t i j) = (∏ i, ∏ j, pair p c t i j) from
        w.pairs_flip p h hs]
    ring
  simp [term,kind,ha,hb,hs.1,hs.2.1,w.ne,w.ne.symm,w.lt,w.lt.not_gt,scalar,legal,R,S,he]
  rw [← w.top_pair p hz hg hu,mul_add,mul_comm _ (w.bulk p c t)]

def mate (t : ℕ) (c : Config n) : Config n :=
  if w.special c t then w.flip c else if c.s w.a = w.b then c else w.conj c

private theorem ns (hs : ¬ w.special c t) : ¬ w.special (w.conj c) t := by
  have ha (i : Fin n) : w.τ i = w.a ↔ i = w.b := by
    simpa only [τb] using w.τ.injective.eq_iff (a := i) (b := w.b)
  have hb (i : Fin n) : w.τ i = w.b ↔ i = w.a := by
    simpa only [τa] using w.τ.injective.eq_iff (a := i) (b := w.a)
  simp [special,conj,Config.x,ha,hb] at hs ⊢
  tauto

theorem mate_sq (h : Admissible w.H t c) : w.mate t (w.mate t c) = c := by
  by_cases hs : w.special c t
  · simp only [mate,hs,w.fs hs,ite_true,ff]
  by_cases ha : c.s w.a = w.b
  · simp only [mate,hs,ha,ite_false,ite_true]
  simp only [mate,hs,ha,w.ns hs,(w.partner h ha).1,ite_false,cc]

theorem mate_mem (h : Admissible w.H t c) : Admissible w.H t (w.mate t c) := by
  unfold mate
  split
  · exact w.fn h (by assumption)
  split
  · exact h
  · exact w.cn h

theorem balance (hz : p.z ≠ 0) (hg : (p.g ^ 2)^2 = 1) (hu : ∀ i, w.u i ^ 2 = 1)
    (h : Admissible w.H t c) :
    w.term p false c t + w.term p false (w.mate t c) t =
      w.term p true c t + w.term p true (w.mate t c) t := by
  unfold mate
  split
  next hs =>
    rcases hs.2.2 with ⟨ha,_⟩|⟨ha,_⟩
    · exact w.critical p hz hg hu h hs ha
    · have he := w.critical p hz hg hu (w.fn h hs) (w.fs hs) (by simp [ha])
      rw [add_comm,add_comm (w.term p true c t)]
      simpa only [ff] using he
  next hs =>
    split
    next ha =>
      have hb : c.s w.b = w.a := by rw [← ha,h.invol]
      have hx := h.strict w.a (ha.symm ▸ w.lt)
      have he := w.st h w.a
      rw [ha] at he
      have hl : c.x t w.a ≤ w.e := by
        rw [Ha] at hx
        by_contra! hi
        exact hs ⟨by omega,by omega,.inr ⟨ha,hb⟩⟩
      simp [term,kind,he,hl,scalar,legal,R,S]
    next hn =>
      obtain ⟨hn',ha,hb⟩ := w.partner h hn
      by_cases ho : Ahead (w.kind c t w.a) (w.kind c t w.b)
      · exact w.regular p hz h hn ho
      by_cases hr : Ahead (w.kind c t w.b) (w.kind c t w.a)
      · have he := w.regular p hz (w.cn h) hn' (by rw [ha,hb]; exact hr)
        rw [add_comm,add_comm (w.term p true c t)]
        simpa only [cc] using he
      have hne := mt w.both hs
      simp only [term,ha,hb,w.scalar_neutral p ho hr hne,w.scalar_neutral p hr ho (mt And.symm hne)]

theorem equal (hz : p.z ≠ 0) (hg : (p.g ^ 2)^2 = 1) (hu : ∀ i, w.u i ^ 2 = 1) (t : ℕ) :
    series p w.A w.u t = series p (w.A ∘ w.τ) (w.u ∘ w.τ) t := by
  change series p (w.D false) (w.v false) t = series p (w.D true) (w.v true) t
  rw [w.series_eq,w.series_eq]
  have he (d : Bool) : (∑ c ∈ domain w.H t, w.term p d (w.mate t c) t) =
      ∑ c ∈ domain w.H t, w.term p d c t := by
    apply sum_nbij' (w.mate t) (w.mate t)
    · exact fun _ h ↦ mem_domain.mpr (w.mate_mem (mem_domain.mp h))
    · exact fun _ h ↦ mem_domain.mpr (w.mate_mem (mem_domain.mp h))
    · exact fun _ h ↦ w.mate_sq (mem_domain.mp h)
    · exact fun _ h ↦ w.mate_sq (mem_domain.mp h)
    · exact fun _ _ ↦ rfl
  have hs := sum_congr (s₁ := domain w.H t) rfl (fun _ h ↦ w.balance p hz hg hu (mem_domain.mp h))
  rw [sum_add_distrib,sum_add_distrib,he,he] at hs
  rw [← two_mul,← two_mul] at hs
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hs

end RamifiedSiegelSeries.Insertion.Swap.Window

namespace RamifiedSiegelSeries.Insertion

/-- The full sum is invariant under a simultaneous adjacent swap of a
maximum and its predecessor, including both units and all tail blocks. -/
theorem series_swap {n e : ℕ} (p : Params) (hz : p.z ≠ 0) (A : Fin n → ℕ)
    (u : Fin n → ℂ) (t : ℕ) (a b : Fin n) (hab : a.val + 1 = b.val) (ha : A a = e+1)
    (hb : A b = e) (hmax : ∀ i, A i ≤ e+1) (hg : (p.g ^ 2)^2 = 1) (hu : ∀ i, u i^2 = 1) :
    series p A u t = series p (A ∘ Equiv.swap a b) (u ∘ Equiv.swap a b) t :=
  Swap.Window.equal ⟨a,b,e,A,u,hab,ha,hb,hmax⟩ p hz hg hu t

end RamifiedSiegelSeries.Insertion
