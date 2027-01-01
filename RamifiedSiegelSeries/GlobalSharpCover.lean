module

public import RamifiedSiegelSeries.GlobalSharpGraph
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Bounded graph charts for integral Lagrangians

The translates of the bottom-right determinant are linear forms in the
ordered Plücker coordinates. Choose finitely many generators over ℤ and
maximize among them. Rank-one symplectic translations then bound every
entry of the graph in this chart by polarization.
-/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Chart
open Matrix Finset
variable {n : ℕ}

def test (a : Sp n ℤ) : Vec n := fun i => ∏ k, a.val (i k) (.inr k)

theorem translate (g a : Sp n ℤ) : delta (g*a) = plucker g ⬝ᵥ test a :=
  plucker_mul g a Sum.inr

private theorem generators (n : ℕ) :
    ∃ T : Finset (Sp n ℤ), T.Nonempty ∧
      ∀ a : Sp n ℤ, ∃ b : ℕ, ∀ g : Sp n ℤ, ∀ m : ℕ,
        (∀ t ∈ T, (delta (g*t)).natAbs ≤ m) → (delta (g*a)).natAbs ≤ b * m := by
  classical
  obtain ⟨S,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := ℤ) (Set.range (test (n := n)))).mp (IsNoetherian.noetherian _)
  choose f hf using (show ∀ x : S, ∃ a : Sp n ℤ, test a = x.val from fun x => hs x.property)
  let T := insert (1 : Sp n ℤ) (univ.image f)
  refine ⟨T,insert_nonempty _ _,fun a => ?_⟩
  have h : test a ∈ Submodule.span ℤ (↑S : Set (Vec n)) := by
    rw [← he]
    exact Submodule.subset_span (Set.mem_range_self a)
  simp_rw [translate]
  generalize test a = w at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    refine ⟨1,fun g m hm => ?_⟩
    rw [one_mul,← show test (f ⟨x,hx⟩) = x from hf _]
    exact hm _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨b,hb⟩ := ix
    obtain ⟨c,hc⟩ := iy
    refine ⟨b+c,fun g m h => ?_⟩
    rw [dotProduct_add,add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hb g m h) (hc g m h))
  | smul k x _ ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨k.natAbs*b,fun g m h => ?_⟩
    rw [dotProduct_smul,smul_eq_mul,Int.natAbs_mul,mul_assoc]
    exact Nat.mul_le_mul_left _ (hb g m h)


def probe (i j : Fin n) (b : Bool) : Fin n → ℤ :=
  Pi.single i 1 + Pi.single j (if b then 1 else -1)

private theorem read_entry {g : Sp n ℤ} (h : delta g ≠ 0) (i j : Fin n) (b : Bool) :
    (delta (g * up (probe i j b)) : ℚ) =
      (delta g : ℚ) * (1 + graph g i i + graph g j j +
         (if b then 2 else -2) * graph g i j) := by
  rw [shear h]
  have e : (fun k => (probe i j b k : ℚ)) =
      Pi.single i 1 + Pi.single j (if b then 1 else -1) := by
    ext k
    simp [probe,Pi.single_apply]
  rw [e]
  cases b <;>
    simp [Matrix.mulVec_add,add_dotProduct,dotProduct_add,single_dotProduct,
      Matrix.mulVec_single,Matrix.col,(graph_symm h).apply i j] <;> ring_nf <;> simp

private theorem bound_entry {g : Sp n ℤ} (h : delta g ≠ 0) {i j : Fin n} {B : ℕ}
    (hb : ∀ b : Bool, (delta (g * up (probe i j b))).natAbs ≤ B * (delta g).natAbs) :
    |graph g i j| ≤ (B : ℚ) := by
  have hv (b : Bool) :
      |1 + graph g i i + graph g j j + (if b then 2 else -2) * graph g i j| ≤ (B : ℚ) := by
    have hp : 0 < |(delta g : ℚ)| := abs_pos.mpr (by exact_mod_cast h)
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_mul,← read_entry h,mul_comm]
    have hh := Nat.cast_le (α := ℚ) |>.mpr (hb b)
    simpa using hh
  have h1 := abs_le.mp (hv true)
  have h2 := abs_le.mp (hv false)
  simp only [ite_true,Bool.false_eq_true,ite_false] at h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cover (n : ℕ) :
    ∃ (T : Finset (Sp n ℤ)) (B : ℕ), ∀ g : Sp n ℤ, ∃ t ∈ T,
      delta (g*t) ≠ 0 ∧ ∀ i j, |graph (g*t) i j| ≤ (B : ℚ) := by
  classical
  obtain ⟨T,hT,h⟩ := generators n
  choose k hk using h
  let b := fun (a : ↥T × Fin n × Fin n × Bool) =>
    k (a.1.val * up (probe a.2.1 a.2.2.1 a.2.2.2))
  refine ⟨T,univ.sup b,fun g => ?_⟩
  obtain ⟨t,ht,hm⟩ := T.exists_max_image (fun t => (delta (g*t)).natAbs) hT
  have hd : delta (g*t) ≠ 0 := by
    intro hz
    have h' := hk g⁻¹ g _ hm
    rw [mul_inv_cancel,hz] at h'
    change (plucker (1 : Sp n ℤ) Sum.inr).natAbs ≤ _ at h'
    simp [plucker_identity] at h'
  refine ⟨t,ht,hd,fun i j => bound_entry hd fun a => ?_⟩
  rw [mul_assoc]
  exact (hk _ g _ hm).trans (Nat.mul_le_mul_right _ (le_sup (f := b)
    (mem_univ (⟨t,ht⟩,i,j,a))))

end RamifiedSiegelSeries.Spherical.Chart
