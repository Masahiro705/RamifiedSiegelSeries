module

public import RamifiedSiegelSeries.FiniteFourierCounts
public import Mathlib.Tactic.FieldSimp

/-!
# Witt extension for symmetric bilinear forms

In a nondegenerate source one can match an anisotropic vector using
at most two reflections, after matching its orthogonal complement by
induction. A degenerate source is enlarged by pairing a radical vector
with a new direction. Choosing the image of that direction requires one
linear extension and one adjustment along the radical.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {m : ℕ} {S : Submodule K V}

private def reflect (B : V →ₗ[K] V →ₗ[K] K) (w : V) : V →ₗ[K] V :=
  LinearMap.id - ((2 / B w w) • B w).smulRight w

private theorem reflect_apply (B : V →ₗ[K] V →ₗ[K] K) (w x : V) :
    reflect B w x = x - ((2 / B w w) * B w x) • w := rfl

private theorem reflect_preserves (h : SplitOdd B m) {w : V} (hw : B w w ≠ 0)
    (x y : V) : B (reflect B w x) (reflect B w y) = B x y := by
  simp only [reflect_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, h.symm x w]
  field_simp
  ring

private theorem match_one (h : SplitOdd B m) {x y : V} (he : B x x = B y y)
    (hd : B (x-y) (x-y) ≠ 0) :
    ∃ R : V →ₗ[K] V, (∀ u v, B (R u) (R v) = B u v) ∧ R x = y ∧
      ∀ u, B x u = 0 → B y u = 0 → R u = u := by
  refine ⟨reflect B (x-y), reflect_preserves h hd, ?_, ?_⟩
  · have hc : 2 / B (x-y) (x-y) * B (x-y) x = 1 := by
      rw [div_mul_eq_mul_div, div_eq_iff hd]
      simp only [map_sub, LinearMap.sub_apply, h.symm y x, he]
      ring
    rw [reflect_apply, hc, one_smul, sub_sub_cancel]
  · intro u hx hy
    simp [reflect_apply, hx, hy]

private theorem match_vector (h : SplitOdd B m) {x y : V} (he : B x x = B y y)
    (hx : B x x ≠ 0) :
    ∃ R : V →ₗ[K] V, (∀ u v, B (R u) (R v) = B u v) ∧ R x = y ∧
      ∀ u, B x u = 0 → B y u = 0 → R u = u := by
  by_cases hd : B (x-y) (x-y) = 0
  · have hs : B (x- -y) (x- -y) ≠ 0 := by
      intro hs
      apply mul_ne_zero h.odd (mul_ne_zero h.odd hx)
      simp only [sub_neg_eq_add, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        ← he] at hd hs
      linear_combination hd + hs
    obtain ⟨R,hR,hx',hfix⟩ := match_one h (y := -y) (by simpa using he) hs
    have hy := he.symm.trans_ne hx
    refine ⟨(reflect B y).comp R, fun u v => (reflect_preserves h hy _ _).trans (hR u v), ?_, ?_⟩
    · rw [LinearMap.comp_apply, hx', map_neg, reflect_apply, div_mul_cancel₀ _ hy, two_smul]
      abel
    · intro u hu hv
      rw [LinearMap.comp_apply, hfix u hu (by simp [hv])]
      simp [reflect_apply, hv]
  exact match_one h he hd

private def RegularOn (B : V →ₗ[K] V →ₗ[K] K) (S : Submodule K V) : Prop :=
  ∀ x ∈ S, (∀ y ∈ S, B y x = 0) → x = 0

private theorem exists_norm_ne (h : SplitOdd B m) (hs : RegularOn B S) (hne : S ≠ ⊥) :
    ∃ x ∈ S, B x x ≠ 0 := by
  by_contra! he
  apply hne
  apply eq_bot_iff.mpr
  intro x hx
  apply hs x hx
  intro y hy
  have ha := he (x+y) (S.add_mem hx hy)
  simp only [map_add, LinearMap.add_apply, he x hx, he y hy, h.symm x y, zero_add, add_zero,
    ← two_mul] at ha
  exact (mul_eq_zero.mp ha).resolve_left h.odd

private theorem orthogonal_part {v x : V} (hv : v ∈ S) (hn : B v v ≠ 0) (hx : x ∈ S) :
    x - (B v x / B v v) • v ∈ S ⊓ (B v).ker :=
  ⟨S.sub_mem hx (S.smul_mem _ hv), LinearMap.mem_ker.mpr (by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self])⟩

private theorem regular_perp (hs : RegularOn B S) {v : V} (hv : v ∈ S) (hn : B v v ≠ 0) :
    RegularOn B (S ⊓ (B v).ker) := by
  intro x hx h
  apply hs x hx.1
  intro y hy
  have hx' := LinearMap.mem_ker.mp hx.2
  simpa [hx'] using h _ (orthogonal_part hv hn hy)

variable [FiniteDimensional K V]

private theorem extend_regular (h : SplitOdd B m) (f : V →ₗ[K] V) (hs : RegularOn B S)
    (hf : ∀ x ∈ S, ∀ y ∈ S, B (f x) (f y) = B x y) :
    ∃ g : V →ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ x ∈ S, g x = f x := by
  generalize hd : finrank K S = d
  induction d using Nat.strong_induction_on generalizing S with
  | ind d ih =>
    by_cases he : S = ⊥
    · subst S
      exact ⟨LinearMap.id, fun _ _ => rfl, by simp⟩
    obtain ⟨v,hv,hn⟩ := exists_norm_ne h hs he
    let T := S ⊓ (B v).ker
    have ht : T < S := lt_of_le_not_ge inf_le_left fun hc => hn (LinearMap.mem_ker.mp (hc hv).2)
    obtain ⟨g,hg,hfix⟩ := ih _ ((Submodule.finrank_lt_finrank_of_lt ht).trans_eq hd)
      (regular_perp hs hv hn) (fun x hx y hy => hf x hx.1 y hy.1) rfl
    obtain ⟨R,hR,hr,hr'⟩ := match_vector h ((hg v v).trans (hf v hv v hv).symm)
      ((hg v v).trans_ne hn)
    refine ⟨R.comp g, fun x y => (hR _ _).trans (hg x y), ?_⟩
    have hT (x) (hx : x ∈ T) : R (g x) = f x := by
      have hp := LinearMap.mem_ker.mp hx.2
      rw [hr' (g x) ((hg _ _).trans hp) (by rw [hfix _ hx, hf _ hv _ hx.1, hp]), hfix _ hx]
    intro x hx
    have hh := hT _ (orthogonal_part hv hn hx)
    rw [map_sub, map_smul, map_sub, map_smul, hr, map_sub, map_smul] at hh
    exact sub_left_inj.mp hh

omit [FiniteDimensional K V] in
private theorem dual_partner (h : SplitOdd B m) {s : V} (hs : s ≠ 0) :
    ∃ x, B s x = 1 := by
  have hn : s ∉ (⊥ : Submodule K V) := hs
  obtain ⟨g,_,he⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule K V) →ₗ[K] K) hn 1
  obtain ⟨x,rfl⟩ := h.perfect g
  exact ⟨x,he⟩

omit [FiniteDimensional K V] in
private theorem image_partner (h : SplitOdd B m) (f : S →ₗ[K] V)
    (hi : Function.Injective f) (hf : ∀ a b : S, B (f a) (f b) = B a b)
    {s : S} (hr : ∀ a : S, B a s = 0) {x : V} (hx : B s x = 1) :
    ∃ y, B y y = B x x ∧ ∀ a : S, B (f a) y = B a x := by
  obtain ⟨r,hrf⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨y,hy⟩ := h.perfect (((B.flip x).domRestrict S).comp r)
  have hp (a : S) : B (f a) y = B a x := by
    have ha : r (f a) = a := DFunLike.congr_fun hrf a
    change B.flip y (f a) = _
    rw [hy, LinearMap.comp_apply, ha]
    rfl
  let c := (B x x - B y y) / 2
  refine ⟨y + c • f s, ?_, fun a => ?_⟩
  · have hc : c * 2 = B x x - B y y := div_mul_cancel₀ _ h.odd
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h.symm y (f s), hp, hf, hr, hx]
    linear_combination hc
  · simp [hp, hf, hr]

omit [FiniteDimensional K V] in
private theorem extend_span_preserves (h : SplitOdd B m) {g : V →ₗ[K] V} {x : V}
    (hS : ∀ a ∈ S, ∀ b ∈ S, B (g a) (g b) = B a b)
    (hX : ∀ a ∈ S, B (g a) (g x) = B a x) (hn : B (g x) (g x) = B x x) :
    ∀ a ∈ S ⊔ Submodule.span K {x}, ∀ b ∈ S ⊔ Submodule.span K {x},
      B (g a) (g b) = B a b := by
  intro a ha b hb
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hb
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hz
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.symm (g x) (g v),
    h.symm x v, hS u hu v hv, hX u hu, hX v hv, hn]

omit [FiniteDimensional K V] in
private theorem enlarge (h : SplitOdd B m) (f : S →ₗ[K] V)
    (hi : Function.Injective f) (hf : ∀ a b : S, B (f a) (f b) = B a b)
    (hs : ¬ RegularOn B S) :
    ∃ T : Submodule K V, S < T ∧ ∃ g : V →ₗ[K] V, Function.Injective (g.domRestrict T) ∧
      (∀ a b : T, B (g a) (g b) = B a b) ∧ ∀ a : S, g a = f a := by
  unfold RegularOn at hs
  push Not at hs
  obtain ⟨s,hs,hr,hn⟩ := hs
  obtain ⟨x,hx⟩ := dual_partner h hn
  have hxs : x ∉ S := fun ha => one_ne_zero (hx.symm.trans ((h.symm s x).trans (hr x ha)))
  obtain ⟨y,hy,hy'⟩ := image_partner h f hi hf (s := ⟨s,hs⟩)
    (fun a => hr a a.property) hx
  obtain ⟨g,hg,hgx⟩ := f.exists_extend_of_notMem hxs y
  have he (a : S) : g a = f a := DFunLike.congr_fun hg a
  have hS (a) (ha : a ∈ S) (b) (hb : b ∈ S) : B (g a) (g b) = B a b := by
    rw [he ⟨a,ha⟩, he ⟨b,hb⟩]
    exact hf _ _
  have hX (a) (ha : a ∈ S) : B (g a) (g x) = B a x := by
    rw [he ⟨a,ha⟩, hgx]
    exact hy' _
  have hp := extend_span_preserves h hS hX (by rwa [hgx])
  let T := S ⊔ Submodule.span K {x}
  have hlt : S < T :=
    lt_of_le_not_ge le_sup_left (fun h' => hxs
      (h' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))))
  refine ⟨T,hlt,g,?_,fun a b => hp a a.property b b.property,he⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨u,hu⟩ hgu
  change g u = 0 at hgu
  have hz : B s u = 0 := by
    rw [← hp s (hlt.le hs) u hu, hgu, map_zero]
  obtain ⟨a,ha,v,hv,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hc : c = 0 := by simpa [h.symm s a, hr a ha, hx] using hz
  have ha0 : (⟨a,ha⟩ : S) = 0 := by
    apply hi
    rw [← he, map_zero]
    simpa [hc] using hgu
  apply Subtype.ext
  simp [hc, show a = 0 from congrArg Subtype.val ha0]

private theorem extend_preserving (h : SplitOdd B m) (f : S →ₗ[K] V) (hi : Function.Injective f)
    (hf : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ g : V →ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ x : S, g x = f x := by
  generalize hd : finrank K V - finrank K S = d
  induction d using Nat.strong_induction_on generalizing S with
  | ind d ih =>
    by_cases hs : RegularOn B S
    · obtain ⟨F,hF⟩ := f.exists_extend
      have he (x : S) : F x = f x := DFunLike.congr_fun hF x
      have hpres (x) (hx : x ∈ S) (y) (hy : y ∈ S) : B (F x) (F y) = B x y := by
        rw [he ⟨x,hx⟩, he ⟨y,hy⟩]
        exact hf _ _
      obtain ⟨g,hg,hg'⟩ := extend_regular h F hs hpres
      exact ⟨g,hg,fun x => (hg' x x.property).trans (he x)⟩
    obtain ⟨T,ht,g,hg,hg',he⟩ := enlarge h f hi hf hs
    have hlt : finrank K V - finrank K T < d := by
      have := Submodule.finrank_lt_finrank_of_lt ht
      have := T.finrank_le
      omega
    obtain ⟨G,hG,hG'⟩ := ih _ hlt (g.domRestrict T) hg hg' rfl
    exact ⟨G,hG,fun x => (hG' ⟨x,ht.le x.property⟩).trans (he x)⟩

/-- Witt's extension theorem (Lemma 10.1). An injective isometry on
any subspace extends to an orthogonal automorphism of the ambient space.
The source is allowed to have a nonzero radical. -/
theorem witt_extension (h : SplitOdd B m) (f : S →ₗ[K] V) (hi : Function.Injective f)
    (hf : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ x : S, g x = f x := by
  obtain ⟨g,hg,he⟩ := extend_preserving h f hi hf
  have hgi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    obtain ⟨y,hy⟩ := dual_partner h hn
    have hh := hg x y
    rw [hx, map_zero, LinearMap.zero_apply, hy] at hh
    exact zero_ne_one hh
  exact ⟨LinearEquiv.ofBijective g ⟨hgi,LinearMap.surjective_of_injective hgi⟩,hg,he⟩

end RamifiedSiegelSeries.FiniteFourier
