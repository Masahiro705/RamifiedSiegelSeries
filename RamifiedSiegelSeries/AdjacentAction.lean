module

public import RamifiedSiegelSeries.Direction
public import RamifiedSiegelSeries.Adjacent
public import RamifiedSiegelSeries.Adjacency

/-! # The tridiagonal action on Weyl values

Inside the tail, the nonzero parameters give a complete sum of the
nontrivial residue character. Only the zero parameter contributes.
Outside the tail, each parameter gives the same raised Weyl value. -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset
open scoped Classical

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} [Fintype (Level π 1)]

theorem exists_adjacency (hp : Irreducible π) (n : ℕ) (F : Type*) [Field F] [Algebra O F] :
    ∃ d : NeighbourData π n, ∀ χ : F → ℂ, TameQuadratic π χ →
      ∀ f : Block n F → ℂ, RamifiedSection π 1 χ f →
      weylValue O (d.act f) = adjacency (Nat.card (Level π 1) : ℝ) (χ (-1)) n (weylValue O f) := by
  obtain ⟨d,hb,hd⟩ := exists_neighbours hp n
  refine ⟨d, fun χ hχ f hf => ?_⟩
  funext i
  rw [adjacency_apply, Complex.ofReal_natCast, mul_assoc, mul_assoc _ (Nat.card _ : ℂ)]
  unfold weylValue NeighbourData.act
  apply sum_directions i
  · intro x hx
    obtain ⟨l,hs,hl⟩ := hd x
    have hl' := (hl i).1.mp hx
    have hv := (hl i).2 hx
    let a := χ (-1) * weylValue O f ⟨i.val-1, by omega⟩
    trans ∑ t, ((if t = (0 : Level π 1) then a else 0) +
      tameResidue π χ t * weylValue O f i)
    · refine sum_congr rfl fun t _ => ?_
      by_cases ht : t = 0
      · subst t
        rw [NeighbourData.rep, hb, hf.neighbour_tail_zero hp hχ (d.hw x) hs i hl' hv,
          ite_eq_left rfl, tameResidue_zero, zero_mul, add_zero]
        rfl
      have hu := unit_of_first_ne hp (show residue π 1 (d.b t) ≠ 0 by rwa [d.hb])
      have he := hχ.residue_apply hp hu
      rw [d.hb] at he
      rw [NeighbourData.rep, hf.neighbour_tail_unit hp hχ (d.hw x) hs i hl' hv hu,
        ite_eq_right ht, zero_add, he]
      rfl
    rw [sum_add_distrib, ← sum_mul, hχ.residue_sum hp, zero_mul, add_zero]
    simp [a, weylValue]
  · intro x hx
    obtain ⟨l,hs,hl⟩ := hd x
    have hl' := lt_of_not_ge (mt (hl i).1.mpr hx)
    simp only [NeighbourData.rep, hf.neighbour_head hp hχ (d.hw x) hs i hl', sum_const,
      card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, min_eq_left (show i.val+1 ≤ n by omega)]

end RamifiedSiegelSeries.Local
