module

public import RamifiedSiegelSeries.SwapWindow

/-!
# Pair factors under a transposition at the maximum

At unequal labels the gain comes from the geometric factor for the
two consecutive positions. At equal labels the geometric factors agree.
Exactly one contribution to θ disappears, either at (b,a) or at (a,s b).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Swap.Window
open Finset Kind
open scoped Classical

variable {n : ℕ} (w : Window n) (p : Params) {t : ℕ} {c : Config n} {i j : Fin n}

def pairs (c : Config n) (t : ℕ) := ∏ i, ∏ j, pair p c t i j

private def theta (c : Config n) (i j : Fin n) :=
  c.b i = c.b j ∧ j < i ∧ i < c.s j ∧ c.s i < c.s j

private def geom (c : Config n) (t : ℕ) (i j : Fin n) :=
  if j < i then p.q ^ max (c.x t i) (c.x t j - 1) *
    (if c.b i < c.b j ∧ c.b j < t then p.q⁻¹ else 1)
  else 1

private theorem pair_eq (c : Config n) (t : ℕ) (i j : Fin n) :
    pair p c t i j = geom p c t i j * (if theta c i j then p.q⁻¹ else 1) := by
  by_cases h : j < i <;> simp [pair,geom,theta,h]

private theorem theta_flip (h : Admissible w.H t c) (hs : w.special c t) (he : theta c i j) :
    theta (w.flip c) i j := by
  obtain ⟨hl,hji,hij,hss⟩ := he
  have hj : w.out j := by
    have := w.adj
    rcases w.tri j with rfl|rfl|ho
    · rcases hs.2.2 with ⟨ha,_⟩|⟨ha,_⟩ <;> omega
    · rcases hs.2.2 with ⟨_,hb⟩|⟨_,hb⟩ <;> omega
    exact ho
  have hsi : (w.flip c).s i = w.τ (c.s i) := by
    rcases w.tri i with rfl|rfl|ho
    · exact w.fa _
    · exact w.fb _
    rw [w.fo c ho, w.τo (w.nos h hs ho)]
  refine ⟨hl,hji,?_,?_⟩
  · rwa [w.fo c hj]
  rw [hsi,w.fo c hj,← w.τo (w.nos h hs hj),w.ltτ _ (w.nos h hs hj)]
  exact hss

theorem pairs_flip (h : Admissible w.H t c) (hs : w.special c t) :
    pairs p (w.flip c) t = pairs p c t := by
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  have he : theta (w.flip c) i j ↔ theta c i j := by
    refine ⟨fun k => ?_,w.theta_flip h hs⟩
    simpa only [ff] using w.theta_flip (w.fn h hs) (w.fs hs) k
  rw [pair_eq,pair_eq,if_congr he rfl rfl]
  rfl

private theorem move_lt (h : i < j) : w.τ i < w.τ j ∨ i = w.a ∧ j = w.b := by
  rcases w.tri i with rfl|rfl|hi
  · rcases w.tri j with rfl|rfl|hj
    · exact (lt_irrefl _ h).elim
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl ((w.ltτ _ hj).mpr h)
  · rcases w.tri j with rfl|rfl|hj
    · exact (w.lt.asymm h).elim
    · exact (lt_irrefl _ h).elim
    · exact .inl ((w.ltτ _ hj).mpr h)
  exact .inl ((w.τlt hi _).mpr h)

private theorem move_gt (h : w.τ i < w.τ j) : i < j ∨ i = w.b ∧ j = w.a := by
  rcases w.move_lt h with h|⟨u,v⟩
  · exact .inl (by simpa only [ττ] using h)
  · exact .inr ⟨w.τ.injective (u.trans w.τb.symm),w.τ.injective (v.trans w.τa.symm)⟩

private def directed (c : Config n) := c.b w.a = c.b w.b →
  (c.s w.a = w.a ∧ c.s w.b < w.a) ∨
  (w.b < c.s w.a ∧ c.s w.b ≤ w.b ∧ c.s w.b ≠ w.a)

private theorem directed_bounds (hd : w.directed c) (he : c.b w.a = c.b w.b) :
    w.a ≤ c.s w.a ∧ w.b ≤ w.τ (c.s w.a) ∧ w.τ (c.s w.b) ≤ w.a := by
  have := w.adj
  rcases hd he with ⟨ha,hb⟩|⟨ha,hb,hn⟩
  · rw [ha,τa,w.τo (show w.out (c.s w.b) by unfold out; omega)]
    omega
  · rw [w.τo (show w.out (c.s w.a) by unfold out; omega)]
    by_cases hh : c.s w.b = w.b
    · rw [hh,τb]; omega
    rw [w.τo (show w.out (c.s w.b) from ⟨hn,hh⟩)]
    omega

private theorem theta_backward (h : Admissible w.H t c) (hd : w.directed c)
    (he : theta (w.conj c) (w.τ i) (w.τ j)) : theta c i j := by
  simp only [theta, cb, cs] at he
  obtain ⟨hl,h₁,h₂,h₃⟩ := he
  have := w.adj
  refine ⟨hl,?_,?_,?_⟩
  · rcases w.move_gt h₁ with h'|⟨hj,hi⟩
    · exact h'
    subst i j
    have hb := (w.directed_bounds hd hl).2.2
    rw [τa] at h₂
    omega
  · rcases w.move_gt h₂ with h'|⟨hi,hj⟩
    · exact h'
    subst i
    have hl' : c.b w.a = c.b w.b := by rw [← hj,h.stable,hl]
    have ha := (w.directed_bounds hd hl').2.1
    rw [← hj,h.invol] at ha
    rw [τb] at h₁
    omega
  · rcases w.move_gt h₃ with h'|⟨hi,hj⟩
    · exact h'
    have hl' : c.b w.a = c.b w.b := by rw [← hj,← hi,h.stable,h.stable,hl]
    obtain ⟨_,ha,hb⟩ := w.directed_bounds hd hl'
    rw [← hj,h.invol] at ha
    rw [← hi,h.invol] at hb
    omega

private def lostI (c : Config n) := if c.s w.a = w.a then w.a else w.b
private def lostJ (c : Config n) := if c.s w.a = w.a then c.s w.b else w.a

private theorem theta_forward (h : Admissible w.H t c) (hd : w.directed c)
    (he : theta c i j) :
    theta (w.conj c) (w.τ i) (w.τ j) ∨
      (i = w.lostI c ∧ j = w.lostJ c) ∧ c.b w.a = c.b w.b := by
  obtain ⟨hl,h₁,h₂,h₃⟩ := he
  have := w.adj
  rcases w.move_lt h₁ with ht|⟨hj,hi⟩
  · rcases w.move_lt h₂ with hu|⟨hi,hj⟩
    · rcases w.move_lt h₃ with hv|⟨hi,hj⟩
      · left; simp only [theta, cb, cs]; exact ⟨hl,ht,hu,hv⟩
      right
      have hl' : c.b w.a = c.b w.b := by rw [← hi,← hj,h.stable,h.stable,hl]
      have ha := (w.directed_bounds hd hl').1
      have hs : c.s w.a = i := by rw [← hi,h.invol]
      have hs' : c.s w.b = j := by rw [← hj,h.invol]
      have he' : c.s w.a = w.a := by omega
      exact ⟨by simp [lostI,lostJ,he',hs',← hs],hl'⟩
    right
    subst i
    have hl' : c.b w.a = c.b w.b := by rw [← hj,h.stable,hl]
    have ha := (w.directed_bounds hd hl').1
    have hs' : c.s w.b = j := by rw [← hj,h.invol]
    have he' : c.s w.a = w.a := by omega
    exact ⟨by simp [lostI,lostJ,he',hs'],hl'⟩
  right
  subst i j
  have ha : c.s w.a ≠ w.a := by omega
  exact ⟨by simp [lostI,lostJ,ha],hl.symm⟩

private theorem theta_lost (h : Admissible w.H t c) (hd : w.directed c)
    (he : c.b w.a = c.b w.b) :
    theta c (w.lostI c) (w.lostJ c) ∧
    ¬ theta (w.conj c) (w.τ (w.lostI c)) (w.τ (w.lostJ c)) := by
  have := w.adj
  rcases hd he with ⟨ha,hb⟩|⟨ha,hb,_⟩
  · simp only [lostI,lostJ,ha,ite_true,theta,cb,cs,h.invol _,h.stable,he,τa,τb]
    exact ⟨⟨trivial,hb,w.lt,w.lt⟩,fun k => w.lt.asymm k.2.2.1⟩
  have hh : c.s w.a ≠ w.a := by omega
  simp only [lostI,lostJ,ite_eq_right hh,theta,τa,τb]
  exact ⟨⟨he.symm,w.lt,ha,hb.trans_lt ha⟩,fun k => w.lt.asymm k.2.1⟩

private def spike (a b : Fin n) (x : ℂ) (i j : Fin n) :=
  if i = a ∧ j = b then x else 1

private theorem prod_spike (a b : Fin n) (x : ℂ) :
    ∏ i, ∏ j, spike a b x i j = x := by
  rw [prod_eq_single_of_mem a (mem_univ _)]
  · simp [spike]
  intro i _ hi
  simp [spike,hi]

private theorem theta_factor (h : Admissible w.H t c) (hd : w.directed c) (i j : Fin n) :
    (if theta c i j then p.q⁻¹ else 1) =
      (if theta (w.conj c) (w.τ i) (w.τ j) then p.q⁻¹ else 1) *
        spike (w.lostI c) (w.lostJ c) (if c.b w.a = c.b w.b then p.q⁻¹ else 1) i j := by
  by_cases h₀ : (i = w.lostI c ∧ j = w.lostJ c) ∧ c.b w.a = c.b w.b
  · obtain ⟨⟨rfl,rfl⟩,he⟩ := h₀
    obtain ⟨ha,hb⟩ := w.theta_lost h hd he
    simp [ha,hb,spike,he]
  have he : theta c i j ↔ theta (w.conj c) (w.τ i) (w.τ j) :=
    ⟨fun h' => (w.theta_forward h hd h').resolve_right h₀, w.theta_backward h hd⟩
  simp [he, spike, ← ite_and, h₀]

private def remGeom (c : Config n) (t : ℕ) (i j : Fin n) :=
  if w.out i ∨ w.out j then geom p c t i j else 1

private theorem geom_old (hx : 0 < c.x t w.a) (i j : Fin n) :
    geom p c t i j = w.remGeom p c t i j *
      spike w.b w.a (p.q ^ max (c.x t w.b) (c.x t w.a - 1)) i j := by
  have hb : ¬ c.b w.a < t := by unfold Config.x at hx; omega
  rcases w.tri i with rfl|rfl|hi
  · rcases w.tri j with rfl|rfl|hj
    · simp [remGeom,geom,spike,w.ne]
    · simp [remGeom,geom,spike,w.ne,w.lt.not_gt]
    · simp [remGeom,spike,hj,w.ne]
  · rcases w.tri j with rfl|rfl|hj
    · simp [remGeom,geom,spike,out,w.lt,hb]
    · simp [remGeom,geom,spike,w.ne.symm]
    · simp [remGeom,spike,hj,hj.1]
  simp [remGeom,spike,hi,hi.2]

private theorem geom_new (hx : 0 < c.x t w.a) (hl : c.x t w.b ≤ c.x t w.a) (i j : Fin n) :
    geom p (w.conj c) t (w.τ i) (w.τ j) = w.remGeom p c t i j *
      spike w.a w.b (p.q ^ c.x t w.a) i j := by
  have hb : ¬ c.b w.a < c.b w.b := by unfold Config.x at hx hl; omega
  have hs : c.x t w.b - 1 ≤ c.x t w.a := by omega
  by_cases ho : w.out i ∨ w.out j
  · have hu : w.τ j < w.τ i ↔ j < i := ho.elim (w.ltτ j) (fun hj => w.τlt hj i)
    have he : ¬ (i = w.a ∧ j = w.b) := fun h => ho.elim (fun k => k.1 h.1) (fun k => k.2 h.2)
    simp only [remGeom,ite_eq_left ho,geom,hu,cx,cb,spike,ite_eq_right he,mul_one]
  unfold remGeom
  rw [ite_eq_right ho]
  simp only [geom,cx,cb,spike]
  rcases w.tri i with rfl|rfl|hi
  · rcases w.tri j with rfl|rfl|hj
    · simp [w.ne]
    · simp [w.lt,hb,max_eq_left hs]
    · exact (ho (.inr hj)).elim
  · rcases w.tri j with rfl|rfl|hj
    · simp [w.lt.not_gt,w.ne.symm]
    · simp [w.ne.symm]
    · exact (ho (.inr hj)).elim
  exact (ho (.inl hi)).elim

private def remainder (c : Config n) (t : ℕ) :=
  (∏ i, ∏ j, w.remGeom p c t i j) *
  (∏ i, ∏ j, if theta (w.conj c) (w.τ i) (w.τ j) then p.q⁻¹ else 1)

private theorem pairs_old (h : Admissible w.H t c) (hx : 0 < c.x t w.a) (hd : w.directed c) :
    pairs p c t =
      w.remainder p c t * p.q ^ max (c.x t w.b) (c.x t w.a - 1) *
        (if c.b w.a = c.b w.b then p.q⁻¹ else 1) := by
  simp only [pairs,pair_eq,w.geom_old p hx,w.theta_factor p h hd,
    prod_mul_distrib,prod_spike,remainder]
  ac_rfl

private theorem pairs_new (hx : 0 < c.x t w.a) (hl : c.x t w.b ≤ c.x t w.a) :
    pairs p (w.conj c) t = w.remainder p c t * p.q ^ c.x t w.a := by
  have he : pairs p (w.conj c) t = ∏ i, ∏ j, pair p (w.conj c) t (w.τ i) (w.τ j) := by
    symm
    simp only [Equiv.prod_comp]
    exact Equiv.prod_comp w.τ (fun i => ∏ j, pair p (w.conj c) t i j)
  rw [he]
  simp only [pair_eq,w.geom_new p hx hl,prod_mul_distrib,prod_spike,remainder]
  ac_rfl

private theorem kind_data (c : Config n) (t : ℕ) (i : Fin n) :
    match w.kind c t i with
    | cold => c.x t i ≤ w.e
    | back => c.x t i = w.e+1 ∧ c.s i < i
    | stay => c.x t i = w.e+1 ∧ c.s i = i
    | go => c.x t i = w.e+1 ∧ i < c.s i
    | peak => w.e+1 < c.x t i := by
  unfold kind
  split_ifs <;> simp <;> omega

private theorem pair_data (h : Admissible w.H t c)
    (hi : (w.kind c t w.a = stay ∨ w.kind c t w.a = go) ∧
        (w.kind c t w.b = cold ∨ w.kind c t w.b = back) ∨
      w.kind c t w.a = peak ∧ w.kind c t w.b ≠ peak ∨
      w.kind c t w.a = go ∧ w.kind c t w.b = stay)
    (hn : c.s w.a ≠ w.b) :
    0 < c.x t w.a ∧ c.x t w.b ≤ c.x t w.a ∧ w.directed c := by
  have ha := w.kind_data c t w.a
  have hb := w.kind_data c t w.b
  have hm : c.s w.b ≠ w.a := by
    intro he
    apply hn
    rw [← he,h.invol]
  have := w.adj
  unfold directed
  rcases hi with ⟨ha'|ha',hb'|hb'⟩|⟨ha',hb'⟩|⟨ha',hb'⟩
  all_goals simp only [ha'] at ha
  case inr.inl =>
    have hb'' : c.x t w.b ≤ w.e+1 := by
      by_contra! hbad
      exact hb' (by simp [kind,hbad,show ¬ c.x t w.b ≤ w.e by omega])
    unfold Config.x at *
    omega
  all_goals
    simp only [hb'] at hb
    unfold Config.x at *
    omega

theorem pairs_conj (h : Admissible w.H t c)
    (hi : (w.kind c t w.a = stay ∨ w.kind c t w.a = go) ∧
        (w.kind c t w.b = cold ∨ w.kind c t w.b = back) ∨
      w.kind c t w.a = peak ∧ w.kind c t w.b ≠ peak ∨
      w.kind c t w.a = go ∧ w.kind c t w.b = stay)
    (hn : c.s w.a ≠ w.b) : pairs p (w.conj c) t = p.q * pairs p c t := by
  obtain ⟨hx,hl,hd⟩ := w.pair_data h hi hn
  rw [w.pairs_new p hx hl,w.pairs_old p h hx hd]
  by_cases he : c.b w.a = c.b w.b
  · have hh : c.x t w.a = c.x t w.b := by simp [Config.x,he]
    rw [ite_eq_left he,← hh,max_eq_left (Nat.sub_le _ _)]
    by_cases hq : p.q = 0
    · simp [hq,zero_pow hx.ne']
    rw [mul_comm p.q, mul_assoc, inv_mul_cancel₀ hq,mul_one]
  · have hh : c.x t w.b ≤ c.x t w.a - 1 := by
      unfold Config.x at *
      omega
    rw [ite_eq_right he,max_eq_right hh,mul_one,← mul_assoc, mul_comm p.q,
      mul_assoc, ← pow_succ', Nat.sub_add_cancel hx]

end RamifiedSiegelSeries.Insertion.Swap.Window
