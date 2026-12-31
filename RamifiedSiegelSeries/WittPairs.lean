module

public import RamifiedSiegelSeries.FiniteFourierCounts
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Isometries between sums of ordered pairs of isotropic subspaces -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module LinearMap

variable {K : Type*} [Field K]

section Helpers
variable {A C E : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup E]
    [Module K A] [Module K C] [Module K E]
    [FiniteDimensional K A] [FiniteDimensional K C]

private theorem match_emb (f : E →ₗ[K] A) (g : E →ₗ[K] C)
    (hf : Function.Injective f) (hg : Function.Injective g) (hd : finrank K A = finrank K C) :
    ∃ e : A ≃ₗ[K] C, ∀ x, e (f x) = g x := by
  let d : A ≃ₗ[K] C := LinearEquiv.ofFinrankEq _ _ hd
  let u := LinearEquiv.ofInjective (d.toLinearMap.comp f) (d.injective.comp hf)
  let v := LinearEquiv.ofInjective g hg
  obtain ⟨w,hw⟩ := Submodule.exists_linearEquiv_restrict_eq (u.symm.trans v)
  refine ⟨d.trans w, fun x ↦ ?_⟩
  have h := hw (u x)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  exact h.symm

omit [FiniteDimensional K A] in
private theorem match_ker (f : A →ₗ[K] E) (g : C →ₗ[K] E)
    (hd : finrank K A = finrank K C) (hr : range f ≤ range g)
    (e : ker f ≃ₗ[K] ker g) :
    ∃ d : A ≃ₗ[K] C, (∀ x, g (d x) = f x) ∧ ∀ x : ker f, d x = e x := by
  obtain ⟨s,hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨r,hr'⟩ := (ker f).subtype.exists_leftInverse_of_injective (ker f).ker_subtype
  let F : A →ₗ[K] C := s.comp (f.codRestrict (range g) (fun x ↦ hr ⟨x,rfl⟩)) +
    (ker g).subtype.comp (e.toLinearMap.comp r)
  have hF (x : A) : g (F x) = f x := by
    rw [show F x = s ⟨f x,hr ⟨x,rfl⟩⟩ + (e (r x) : C) by rfl, map_add,
      mem_ker.mp (e (r x)).property, add_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hs ⟨f x,hr ⟨x,rfl⟩⟩)
  have hFe (x : ker f) : F x = e x := by
    have hx : (⟨f x,hr ⟨x,rfl⟩⟩ : range g) = 0 := Subtype.ext (mem_ker.mp x.property)
    have he : r x = x := DFunLike.congr_fun hr' x
    rw [show F x = s ⟨f x,hr ⟨x,rfl⟩⟩ + (e (r x) : C) by rfl, hx, map_zero, zero_add, he]
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    let z : ker f := ⟨x, mem_ker.mpr (by rw [← hF, hx, map_zero])⟩
    exact congrArg Subtype.val (e.injective (show e z = e 0 from by
      rw [map_zero]
      exact Subtype.ext ((hFe z).symm.trans hx)))
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq F hi hd,hF,hFe⟩

variable {W : Type*} [AddCommGroup W] [Module K W]

private theorem match_rad (f : E →ₗ[K] A) (g : E →ₗ[K] C)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (P : A →ₗ[K] W) {W' : Type*} [AddCommGroup W'] [Module K W'] (Q : C →ₗ[K] W')
    (hP : ∀ x, P (f x) = 0) (hQ : ∀ x, Q (g x) = 0)
    (hd : finrank K A = finrank K C) (hr : finrank K (range P) = finrank K (range Q)) :
    ∃ e : ker P ≃ₗ[K] ker Q, ∀ x, (e ⟨f x,mem_ker.mpr (hP x)⟩ : C) = g x := by
  have hk : finrank K (ker P) = finrank K (ker Q) := by
    have := P.finrank_range_add_finrank_ker
    have := Q.finrank_range_add_finrank_ker
    omega
  obtain ⟨e,he⟩ := match_emb (f.codRestrict _ (fun x ↦ mem_ker.mpr (hP x)))
    (g.codRestrict _ (fun x ↦ mem_ker.mpr (hQ x)))
    (fun _ _ h ↦ hf (congrArg Subtype.val h)) (fun _ _ h ↦ hg (congrArg Subtype.val h)) hk
  exact ⟨e,fun x ↦ congrArg Subtype.val (he x)⟩

variable [FiniteDimensional K E] [FiniteDimensional K W]

private theorem match_pair {T : Type*} [AddCommGroup T] [Module K T]
    (x : T →ₗ[K] A) (y : T →ₗ[K] E) (x' : T →ₗ[K] C) (y' : T →ₗ[K] W)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hx' : Function.Injective x') (hy' : Function.Injective y')
    (P : A →ₗ[K] Dual K E) (Q : C →ₗ[K] Dual K W)
    (hP : ∀ z, P (x z) = 0) (hQ : ∀ z, Q (x' z) = 0)
    (hP' : ∀ z a, P a (y z) = 0) (hQ' : ∀ z c, Q c (y' z) = 0)
    (hi : finrank K A = finrank K C) (hj : finrank K E = finrank K W)
    (hr : finrank K (range P) = finrank K (range Q)) :
    ∃ (d : A ≃ₗ[K] C) (e : E ≃ₗ[K] W), (∀ a b, Q (d a) (e b) = P a b) ∧
      (∀ z, d (x z) = x' z) ∧ ∀ z, e (y z) = y' z := by
  obtain ⟨r,hr⟩ := match_rad x x' hx hx' P Q hP hQ hi hr
  obtain ⟨d,hd⟩ := match_emb (ker P).subtype ((ker Q).subtype.comp r.toLinearMap)
    (ker P).subtype_injective ((ker Q).subtype_injective.comp r.injective) hi
  let R := Q.comp d.toLinearMap
  have hk : ker R = ker P := by
    ext a
    constructor
    · intro ha
      let z : ker Q := ⟨d a,ha⟩
      have he : d ((r.symm z) : A) = d a := by
        refine (hd (r.symm z)).trans ?_
        change (r (r.symm z) : C) = d a
        rw [r.apply_symm_apply]
      exact d.injective he ▸ (r.symm z).property
    · intro ha
      change d a ∈ ker Q
      exact (hd ⟨a,ha⟩).symm ▸ (r ⟨a,ha⟩).property
  let F := P.dualMap.comp (Module.evalEquiv K E).toLinearMap
  let G := R.dualMap.comp (Module.evalEquiv K W).toLinearMap
  have he : range F = range G := by
    dsimp only [F,G]
    rw [range_comp_of_range_eq_top _ (LinearEquiv.range _),
      range_comp_of_range_eq_top _ (LinearEquiv.range _),
      range_dualMap_eq_dualAnnihilator_ker, range_dualMap_eq_dualAnnihilator_ker, hk]
  obtain ⟨s,hs⟩ := match_rad y y' hy hy' F G
    (fun z ↦ LinearMap.ext (hP' z)) (fun z ↦ LinearMap.ext (fun a ↦ hQ' z (d a))) hj
    (by rw [he])
  obtain ⟨e,he',he''⟩ := match_ker F G hj he.le s
  refine ⟨d,e,fun a b ↦ DFunLike.congr_fun (he' b) a,?_,?_⟩
  · exact fun z ↦ (hd ⟨x z,mem_ker.mpr (hP z)⟩).trans (hr z)
  · exact fun z ↦ (he'' ⟨y z,mem_ker.mpr (LinearMap.ext (hP' z))⟩).trans (hs z)

end Helpers

variable {V : Type*} [AddCommGroup V] [Module K V] {m : ℕ}
    {B : V →ₗ[K] V →ₗ[K] K} {X Y X' Y' : Submodule K V}

private def addPair (X Y : Submodule K V) : X × Y →ₗ[K] (X ⊔ Y : Submodule K V) :=
  (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)

private theorem addPair_surj (X Y : Submodule K V) : Function.Surjective (addPair X Y) := by
  intro z
  obtain ⟨x,hx,y,hy,h⟩ := Submodule.mem_sup.mp z.property
  exact ⟨(⟨x,hx⟩,⟨y,hy⟩), Subtype.ext h⟩

variable [Fintype V]

private theorem glue (d : X ≃ₗ[K] X') (e : Y ≃ₗ[K] Y')
    (h : ∀ (x : X) (y : Y), (x:V) = y → (d x : V) = e y)
    (hd : finrank K (X ⊔ Y : Submodule K V) = finrank K (X' ⊔ Y' : Submodule K V)) :
    ∃ f : (X ⊔ Y : Submodule K V) →ₗ[K] V, Function.Injective f ∧
      ∀ x y, f (addPair X Y (x,y)) = (d x : V) + e y := by
  let F := addPair X Y
  let G := (addPair X' Y').comp (d.prodCongr e).toLinearMap
  have hk : ker F ≤ ker G := by
    rintro ⟨x,y⟩ hxy
    have hz : (x:V) + y = 0 := congrArg Subtype.val (mem_ker.mp hxy)
    have hh := h x (-y) (eq_neg_of_add_eq_zero_left hz)
    rw [map_neg,Submodule.coe_neg] at hh
    exact mem_ker.mpr (Subtype.ext (show (d x : V) + e y = 0 by rw [hh,neg_add_cancel]))
  let f := F.liftOfSurjective (addPair_surj _ _) ⟨G,hk⟩
  have hf (z : X × Y) : f (F z) = G z := LinearMap.equivOfSurjective_apply _ _
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨w,rfl⟩ := addPair_surj X' Y' z
    obtain ⟨v,rfl⟩ := (d.prodCongr e).surjective w
    exact ⟨F v,hf v⟩
  have hi : Function.Injective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  exact ⟨(X' ⊔ Y' : Submodule K V).subtype.comp f,
    (Submodule.subtype_injective _).comp hi, fun x y ↦ congrArg Subtype.val (hf (x,y))⟩

/-- The four invariants of Proposition 11.1 determine a partial isometry
on the sum carrying each of the two isotropic subspaces into its partner. -/
theorem pair_partial_isometry (h : SplitOdd B m) (hx : Isotropic B X) (hy : Isotropic B Y)
    (hx' : Isotropic B X') (hy' : Isotropic B Y')
    (hi : finrank K X = finrank K X') (hj : finrank K Y = finrank K Y')
    (hk : pairingRank B X Y = pairingRank B X' Y')
    (ht : finrank K (X ⊓ Y : Submodule K V) = finrank K (X' ⊓ Y' : Submodule K V)) :
    ∃ f : (X ⊔ Y : Submodule K V) →ₗ[K] V, Function.Injective f ∧
      (∀ x y, B (f x) (f y) = B x y) ∧
      (∀ x : X, f ⟨x, (show X ≤ X ⊔ Y from le_sup_left) x.property⟩ ∈ X') ∧
      (∀ y : Y, f ⟨y, (show Y ≤ X ⊔ Y from le_sup_right) y.property⟩ ∈ Y') := by
  let z : (X ⊓ Y : Submodule K V) ≃ₗ[K] (X' ⊓ Y' : Submodule K V) := LinearEquiv.ofFinrankEq _ _ ht
  let x := Submodule.inclusion (show X ⊓ Y ≤ X from inf_le_left)
  let y := Submodule.inclusion (show X ⊓ Y ≤ Y from inf_le_right)
  let x' := (Submodule.inclusion (show X' ⊓ Y' ≤ X' from inf_le_left)).comp z.toLinearMap
  let y' := (Submodule.inclusion (show X' ⊓ Y' ≤ Y' from inf_le_right)).comp z.toLinearMap
  let P := (pairMap B Y).domRestrict X
  let Q := (pairMap B Y').domRestrict X'
  have hr : finrank K (range P) = finrank K (range Q) := by
    rw [pairingRank_symm h.symm X Y, pairingRank_symm h.symm X' Y', pairingRank, pairingRank,
      ← range_domRestrict, ← range_domRestrict] at hk
    exact hk
  obtain ⟨d,e,hde,hd,he⟩ := match_pair x y x' y'
    (fun _ _ h ↦ Subtype.ext (congrArg (fun v : X ↦ (v:V)) h))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun v : Y ↦ (v:V)) h))
    (fun _ _ h ↦ z.injective (Subtype.ext (congrArg (fun v : X' ↦ (v:V)) h)))
    (fun _ _ h ↦ z.injective (Subtype.ext (congrArg (fun v : Y' ↦ (v:V)) h))) P Q
    (fun u ↦ LinearMap.ext fun b ↦ hy _ b.property _ u.property.2)
    (fun u ↦ LinearMap.ext fun b ↦ hy' _ b.property _ (z u).property.2)
    (fun u a ↦ hx _ u.property.1 _ a.property)
    (fun u a ↦ hx' _ (z u).property.1 _ a.property) hi hj hr
  have ha (a : X) (b : Y) (hab : (a:V) = b) : (d a : V) = e b := by
    let u : (X ⊓ Y : Submodule K V) := ⟨a, a.property, hab.symm ▸ b.property⟩
    have heq : y u = b := Subtype.ext hab
    rw [← heq, he, show a = x u from rfl, hd]
    rfl
  obtain ⟨f,hf,hf'⟩ := glue d e ha (by
    have := Submodule.finrank_sup_add_finrank_inf_eq X Y
    have := Submodule.finrank_sup_add_finrank_inf_eq X' Y'
    omega)
  refine ⟨f,hf,?_,?_,?_⟩
  · intro u v
    obtain ⟨⟨a,b⟩,rfl⟩ := addPair_surj X Y u
    obtain ⟨⟨c,w⟩,rfl⟩ := addPair_surj X Y v
    have hb (a : X) (b : Y) : B (e b) (d a) = B b a := hde a b
    rw [hf',hf']
    change _ = B ((a:V) + b) ((c:V) + w)
    simp only [map_add,LinearMap.add_apply,hx _ a.property _ c.property,hy _ b.property _ w.property,
      hx' _ (d a).property _ (d c).property,hy' _ (e b).property _ (e w).property,
      h.symm (d a) (e w),h.symm a w,hb]
  · intro a
    have hh := hf' a 0
    rw [map_zero,Submodule.coe_zero,add_zero] at hh
    rw [show (⟨a,(show X ≤ X ⊔ Y from le_sup_left) a.property⟩ : (X ⊔ Y : Submodule K V)) = addPair X Y (a,0) from
      Subtype.ext (add_zero _).symm, hh]
    exact (d a).property
  · intro b
    have hh := hf' 0 b
    rw [map_zero,Submodule.coe_zero,zero_add] at hh
    rw [show (⟨b,(show Y ≤ X ⊔ Y from le_sup_right) b.property⟩ : (X ⊔ Y : Submodule K V)) = addPair X Y (0,b) from
      Subtype.ext (zero_add _).symm, hh]
    exact (e b).property

end RamifiedSiegelSeries.FiniteFourier
