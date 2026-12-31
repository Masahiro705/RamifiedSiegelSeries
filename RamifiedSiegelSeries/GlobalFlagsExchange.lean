module

public import RamifiedSiegelSeries.GlobalFlagsExchangeLine

/-!
# Exchanging the two integral flag sums

The same oriented plane and the same signed vector occur on both
sides. In particular this is an exact bijection, without factors for
the signs or multiplicities from basis choices.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Matrix Comparison EisensteinSeries


theorem pairRow_eq {β γ : Sp 2 ℤ} (hb : FixLast β) (hc : FixLast γ)
    (h : plucker β = plucker γ) : pairRow β = pairRow γ := by
  funext i
  fin_cases i
  · have he := congrFun h ![.inl 0,.inr 1]
    simpa [plucker,det_fin_two,fixed_entry hb,fixed_entry hc,Matrix.one_apply,pairRow] using he
  · have he := congrFun h ![.inr 0,.inr 1]
    simpa [plucker,det_fin_two,fixed_entry hb,fixed_entry hc,Matrix.one_apply,pairRow] using he

theorem side_injective (δ : Sp 2 ℤ) : Function.Injective (fun u : Prim => side δ u.val) := by
  intro u t h
  obtain ⟨β,hb,hu⟩ := basic_complete u
  obtain ⟨γ,hc,ht⟩ := basic_complete t
  have he : plucker (β*δ) = plucker (γ*δ) := by
    rw [side_mul _ hb,side_mul _ hc,hu,ht]
    exact h
  have he' := plucker_right (g := β*δ) (h := γ*δ) (a := 1) (by rw [one_smul,he]) δ⁻¹
  rw [one_smul,mul_inv_cancel_right,mul_inv_cancel_right] at he'
  exact Subtype.ext (hu.symm.trans ((pairRow_eq hb hc he').trans ht))

def SameFlag (x : ↥(oriented 2) × Prim) (y : Line × Prim) : Prop :=
  y.1.val = embed (liftFrame x.1) x.2.val ∧ x.1.val = side (frame y.1) y.2.val

theorem SameFlag.forward (x : ↥(oriented 2) × Prim) : ∃ y, SameFlag x y := by
  obtain ⟨l,he,h⟩ := line_of_plane x.1 x.2
  obtain ⟨t,ht⟩ := line_coordinates h
  exact ⟨(l,t),he,ht⟩

theorem SameFlag.backward (y : Line × Prim) : ∃ x, SameFlag x y := by
  obtain ⟨v,he,h⟩ := plane_of_line y.1 y.2
  obtain ⟨u,hu⟩ := plane_coordinates h
  exact ⟨(v,u),hu,he⟩

theorem SameFlag.unique_left {x x' : ↥(oriented 2) × Prim} {y : Line × Prim}
    (h : SameFlag x y) (h' : SameFlag x' y) : x = x' := by
  have he : x.1 = x'.1 := Subtype.ext (h.2.trans h'.2.symm)
  refine Prod.ext he (Subtype.ext (embed_injective (liftFrame x.1) ?_))
  rw [← h.1,he,← h'.1]

theorem SameFlag.unique_right {x : ↥(oriented 2) × Prim} {y y' : Line × Prim}
    (h : SameFlag x y) (h' : SameFlag x y') : y = y' := by
  have he : y.1 = y'.1 := Subtype.ext (h.1.trans h'.1.symm)
  refine Prod.ext he (side_injective (frame y.1) ?_)
  change side (frame y.1) y.2.val = side (frame y.1) y'.2.val
  rw [← h.2,he,← h'.2]

def exchange : (↥(oriented 2) × Prim) ≃ (Line × Prim) where
  toFun x := (SameFlag.forward x).choose
  invFun y := (SameFlag.backward y).choose
  left_inv x := SameFlag.unique_left (SameFlag.backward _).choose_spec
    (SameFlag.forward x).choose_spec
  right_inv y := SameFlag.unique_right (SameFlag.forward _).choose_spec
    (SameFlag.backward y).choose_spec

theorem exchange_line (v : oriented 2) (u : Prim) :
    (exchange (v,u)).1.val = embed (liftFrame v) u.val :=
  (SameFlag.forward (v,u)).choose_spec.1

theorem exchange_side (v : oriented 2) (u : Prim) :
    v.val = side (frame (exchange (v,u)).1) (exchange (v,u)).2.val :=
  (SameFlag.forward (v,u)).choose_spec.2

theorem exchange_symm_line (l : Line) (t : Prim) :
    l.val = embed (liftFrame (exchange.symm (l,t)).1) (exchange.symm (l,t)).2.val :=
  (SameFlag.backward (l,t)).choose_spec.1

theorem exchange_symm_side (l : Line) (t : Prim) :
    (exchange.symm (l,t)).1.val = side (frame l) t.val :=
  (SameFlag.backward (l,t)).choose_spec.2

end RamifiedSiegelSeries.Spherical.Flag
