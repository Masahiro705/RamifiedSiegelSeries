module

public import RamifiedSiegelSeries.Neighbour

/-! # Splitting the rank-one directions at a Weyl representative -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset
open scoped Classical
variable {O : Type*} [CommRing O] {π : O} {n : ℕ}

private def lift₀ (π : O) (a : Level π 1) : O :=
  if a = 0 then 0 else Function.surjInv (residue_surjective π 1) a

private theorem lift₀_spec (π : O) (a : Level π 1) : residue π 1 (lift₀ π a) = a := by
  by_cases ha : a = 0
  · simp [ha, lift₀]
  · rw [lift₀, ite_eq_right ha, Function.surjInv_eq (residue_surjective π 1)]

private theorem first_exists (x : Direction π n) :
    ∃ l, x.val l ≠ 0 ∧ ∀ j, j < l → x.val j = 0 := by
  let s := univ.filter (fun j => x.val j ≠ 0)
  have hn : s.Nonempty := by
    by_contra he
    exact x.property (funext fun j => by
      by_contra hh
      exact he ⟨j,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
  exact ⟨s.min' hn,(mem_filter.mp (s.min'_mem hn)).2,fun j hj => by
    by_contra hh
    exact hj.not_ge (s.min'_le _ (mem_filter.mpr ⟨mem_univ _,hh⟩))⟩

def inTail (i : Fin (n+1)) (x : Direction π n) : Prop :=
  ∀ j : Fin n, j.val + i.val < n → x.val j = 0

theorem exists_neighbours [IsDomain O] [IsDiscreteValuationRing O] (hp : Irreducible π)
    (n : ℕ) : ∃ d : NeighbourData π n, d.b 0 = 0 ∧ ∀ x : Direction π n, ∃ l : Fin n,
      (∀ j, j ≠ l → d.w x j = 0) ∧ ∀ i : Fin (n+1),
      (inTail i x ↔ n ≤ l.val + i.val) ∧
      (inTail i x → ∀ j : Fin n, j.val + i.val < n → d.v x j = 0) := by
  let l := fun x : Direction π n => (first_exists x).choose
  have hl (x : Direction π n) : x.val (l x) ≠ 0 ∧ ∀ j, j < l x → x.val j = 0 :=
    (first_exists x).choose_spec
  let d : NeighbourData π n := {
    v := fun x j => lift₀ π (x.val j)
    w := fun x => Pi.single (l x) (Ring.inverse (lift₀ π (x.val (l x))))
    b := lift₀ π
    hv := fun _ _ => lift₀_spec _ _
    hb := lift₀_spec _
    hw := fun x => by
      rw [dotProduct_single]
      exact Ring.mul_inverse_cancel _ (unit_of_first_ne hp (by rw [lift₀_spec]; exact (hl x).1)) }
  refine ⟨d, by simp [d,lift₀], fun x => ⟨l x,fun j hj => Pi.single_eq_of_ne hj _, fun i => ?_⟩⟩
  refine ⟨⟨fun h => le_of_not_gt (fun h' => (hl x).1 (h _ h')), ?_⟩, ?_⟩
  · intro h j hj
    exact (hl x).2 j (by omega)
  · intro h j hj
    simp [d, h j hj, lift₀]

private def tailIndex (i : Fin (n+1)) (k : Fin i.val) : Fin n := ⟨n-i.val+k.val,by omega⟩

private def tailEquiv (i : Fin (n+1)) :
    {x : Direction π n // inTail i x} ≃ Direction π i.val where
  toFun x := ⟨fun k => x.val.val (tailIndex i k),fun he => x.val.property (by
    funext j
    by_cases h : j.val + i.val < n
    · exact x.property _ h
    · let k : Fin i.val := ⟨j.val + i.val - n, by omega⟩
      rw [show j = tailIndex i k by ext; simp only [tailIndex,k]; omega]
      exact congrFun he k)⟩
  invFun y := ⟨⟨fun j => if h : j.val + i.val < n then 0 else
      y.val ⟨j.val+i.val-n,by omega⟩, fun he => y.property (by
        funext k
        have hh := congrFun he (tailIndex i k)
        dsimp only [Pi.zero_apply] at hh
        rw [dite_eq_right (by dsimp [tailIndex]; omega)] at hh
        change y.val k = 0
        rw [← hh]; apply congrArg y.val; ext; simp [tailIndex]; omega)⟩,
    fun j hj => dite_eq_left hj⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    dsimp
    split
    · exact (x.property _ (by assumption)).symm
    · apply congrArg x.val.val; ext; simp [tailIndex]; omega
  right_inv y := by
    apply Subtype.ext
    funext k
    dsimp
    rw [dite_eq_right (by dsimp [tailIndex]; omega)]
    apply congrArg y.val; ext; simp [tailIndex]; omega

variable [Fintype (Level π 1)]

private theorem dir_count (π : O) [Fintype (Level π 1)] (n : ℕ) :
    (Fintype.card (Direction π n) : ℂ) = (Nat.card (Level π 1) : ℂ)^n - 1 := by
  have h : Fintype.card {x : Fin n → Level π 1 // x = 0} = 1 := by
    exact Fintype.card_eq_one_iff.mpr ⟨⟨0,rfl⟩,fun x => Subtype.ext x.property⟩
  unfold Direction
  rw [Fintype.card_subtype_compl (fun x : Fin n → Level π 1 => x = 0), h,
    Nat.cast_sub Fintype.card_pos, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.card_eq_fintype_card,Nat.cast_one]

theorem sum_directions (i : Fin (n+1)) (f : Direction π n → ℂ) (a b : ℂ)
    (ha : ∀ x, inTail i x → f x = a) (hb : ∀ x, ¬ inTail i x → f x = b) :
    ∑ x, f x = ((Nat.card (Level π 1) : ℂ)^i.val - 1)*a +
      ((Nat.card (Level π 1) : ℂ)^n - (Nat.card (Level π 1) : ℂ)^i.val)*b := by
  have hc : (Fintype.card {x : Direction π n // inTail i x} : ℂ) =
      (Nat.card (Level π 1) : ℂ)^i.val-1 := by
    rw [Fintype.card_congr (tailEquiv i), dir_count]
  have hle := Fintype.card_le_of_injective
    (fun x : {x : Direction π n // inTail i x} => x.val) Subtype.val_injective
  rw [← Fintype.sum_subtype_add_sum_subtype (inTail i)]
  have hB (y : {x : Direction π n // ¬ inTail i x}) := hb y.val y.property
  simp only [ha _ (Subtype.property _),hB, sum_const, card_univ, nsmul_eq_mul]
  rw [Fintype.card_subtype_compl (inTail i),Nat.cast_sub hle, hc,dir_count]
  ring

end RamifiedSiegelSeries.Local
