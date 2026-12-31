module

public import RamifiedSiegelSeries.ThetaResidueLattice

/-!
# Even unimodular lattices in standard rational quadratic space

From self-duality alone, we derive full rank and the existence of a
common positive even denominator N. Reduction modulo N² of the scaled
lattice yields a self-dual code with norms divisible by 2N².
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Finset
open scoped Classical

abbrev RationalSpace (k : ℕ) := Fin (2*k) → ℚ

def rationalPair {k : ℕ} (x y : RationalSpace k) : ℚ := ∑ i, x i * y i

structure EvenUnimodular (k : ℕ) where
  points : AddSubgroup (RationalSpace k)
  dual : ∀ y, y ∈ points ↔ ∀ x ∈ points, ∃ m : ℤ, rationalPair x y = m
  even : ∀ x ∈ points, ∃ m : ℤ, rationalPair x x = 2*m

namespace EvenUnimodular
open Residue
variable {k : ℕ} (L : EvenUnimodular k)

def axis (i : Fin (2*k)) : RationalSpace k := Pi.single i 1

theorem dual_functional (f : RationalSpace k →ₗ[ℚ] ℚ) (x : RationalSpace k) :
    rationalPair x (fun i => f (axis i)) = f x := by
  have he' (i : Fin (2*k)) : x i • axis i = Pi.single i (x i) := by
    funext j
    by_cases hij : j = i <;> simp [axis,hij]
  simp only [rationalPair,← smul_eq_mul,← map_smul,← map_sum,he',univ_sum_single]

theorem span_top : Submodule.span ℚ (L.points : Set (RationalSpace k)) = ⊤ := by
  by_contra h
  obtain ⟨f,hf,hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let y : RationalSpace k := fun i => f (axis i)
  have he (x) : rationalPair x y = f x := dual_functional f x
  have hzero (x) (hx : x ∈ L.points) : rationalPair x y = 0 :=
    (he x).trans (LinearMap.mem_ker.mp (hle (Submodule.subset_span hx)))
  have hy : y ∈ L.points := (L.dual y).mpr fun x hx => ⟨0,by rw [hzero x hx,Int.cast_zero]⟩
  have hy0 : y = 0 := by
    have hy' := (sum_eq_zero_iff_of_nonneg (f := fun i => y i * y i)
      (fun i _ => mul_self_nonneg _)).mp (hzero y hy)
    exact funext fun i => mul_self_eq_zero.mp (hy' i (mem_univ _))
  apply hf
  apply LinearMap.ext
  intro x
  rw [← he,hy0]
  simp [rationalPair]

section Frame
variable (D : AddSubgroup (RationalSpace k))
    (hspan : Submodule.span ℚ (D : Set (RationalSpace k)) = ⊤)
include hspan

theorem multiple_mem_of_span (v : RationalSpace k) : ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ D := by
  have hv : v ∈ Submodule.span ℚ (D : Set (RationalSpace k)) := by simp [hspan]
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1,one_ne_zero,by rw [one_smul]; exact hx⟩
  | zero => exact ⟨1,one_ne_zero,by rw [one_smul]; exact D.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,hm,hx⟩ := hx
    obtain ⟨n,hn,hy⟩ := hy
    refine ⟨m*n,mul_ne_zero hm hn,?_⟩
    rw [smul_add,← smul_smul,smul_comm m n,← smul_smul]
    exact D.add_mem (D.nsmul_mem hx n) (D.nsmul_mem hy m)
  | smul a x _ hx =>
    obtain ⟨n,hn,hx⟩ := hx
    refine ⟨a.den*n,mul_ne_zero a.den_ne_zero hn,?_⟩
    convert D.zsmul_mem hx a.num using 1
    funext i
    simp only [Pi.smul_apply]
    simp only [nsmul_eq_mul,zsmul_eq_mul,smul_eq_mul,Nat.cast_mul]
    rw [← Rat.den_mul_eq_num]
    ring

theorem exists_frame_of_span : ∃ N : ℕ, N ≠ 0 ∧ Even N ∧
    ∀ i : Fin (2*k), N • axis i ∈ D := by
  choose n hn h using fun i => multiple_mem_of_span D hspan (axis i)
  refine ⟨2 * ∏ i, n i,mul_ne_zero (by decide)
    (prod_ne_zero_iff.mpr fun i _ => hn i),even_two_mul _,?_⟩
  intro i
  have hd : n i ∣ 2 * ∏ j, n j := dvd_mul_of_dvd_right (dvd_prod_of_mem n (mem_univ i)) _
  obtain ⟨m,hm⟩ := hd
  rw [hm,mul_comm (n i) m,← smul_smul]
  exact D.nsmul_mem (h i) m

end Frame

theorem multiple_mem (v : RationalSpace k) : ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ L.points :=
  multiple_mem_of_span _ L.span_top v

theorem exists_frame : ∃ N : ℕ, N ≠ 0 ∧ Even N ∧
    ∀ i : Fin (2*k), N • axis i ∈ L.points := exists_frame_of_span _ L.span_top

def denom := L.exists_frame.choose

instance : NeZero L.denom := ⟨L.exists_frame.choose_spec.1⟩

theorem denom_even : Even L.denom := L.exists_frame.choose_spec.2.1

theorem axis_mem (i : Fin (2*k)) : L.denom • axis i ∈ L.points :=
  L.exists_frame.choose_spec.2.2 i

theorem coord_int (x : RationalSpace k) (hx : x ∈ L.points) (i : Fin (2*k)) :
    ∃ n : ℤ, L.denom * x i = (n:ℚ) := by
  obtain ⟨n,hn⟩ := (L.dual x).mp hx _ (L.axis_mem i)
  exact ⟨n,by simpa [rationalPair,axis,Pi.single_apply,mul_ite,ite_mul] using hn⟩

def scale (v : Fin (2*k) → ℤ) : RationalSpace k := fun i => v i / (L.denom:ℚ)

theorem scale_surj (x : RationalSpace k) (hx : x ∈ L.points) :
    ∃ v, L.scale v = x := by
  choose v hv using L.coord_int x hx
  exact ⟨v,funext fun i => by
    rw [scale,← hv,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L.denom))]⟩

theorem scale_inj : Function.Injective L.scale := by
  intro v w h
  funext i
  exact Int.cast_injective (div_left_inj₀ (Nat.cast_ne_zero.mpr (NeZero.ne L.denom) :
    (L.denom:ℚ) ≠ 0) |>.mp (congrFun h i))


theorem scale_pair (u v : Fin (2*k) → ℤ) :
    rationalPair (L.scale u) (L.scale v) =
      ((∑ i, u i * v i : ℤ):ℚ) / (↑(L.denom^2 : ℕ) : ℚ) := by
  simp only [rationalPair,scale,Int.cast_sum,Int.cast_mul,Nat.cast_mul,Finset.sum_div,
    div_mul_div_comm,sq]

theorem orthogonal_iff (u v : Fin (2*k) → ℤ) :
    (∑ i, reduce (L.denom^2) u i * reduce (L.denom^2) v i = 0) ↔
      ∃ m : ℤ, rationalPair (L.scale u) (L.scale v) = m := by
  have hn : (↑(L.denom^2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
  rw [scale_pair]
  simp only [reduce,← Int.cast_mul,← Int.cast_sum,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,(div_eq_iff hn).mpr ?_⟩
    rw [hm,Int.cast_mul,Int.cast_natCast,mul_comm]
  rintro ⟨m,hm⟩
  refine ⟨m,?_⟩
  have h := (div_eq_iff hn).mp hm
  rw [mul_comm (m:ℚ)] at h
  exact_mod_cast h

def words : AddSubgroup (Fin (2*k) → ZMod (L.denom^2)) where
  carrier := {x | ∃ v, reduce (L.denom^2) v = x ∧ L.scale v ∈ L.points}
  zero_mem' := ⟨0,by ext; simp [reduce],by rw [show L.scale 0 = 0 by ext; simp [scale]]; exact L.points.zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩
    refine ⟨u+v,by ext; simp [reduce],?_⟩
    convert L.points.add_mem hu hv using 1
    ext i
    simp [scale,add_div]
  neg_mem' := by
    rintro _ ⟨v,rfl,hv⟩
    refine ⟨-v,by ext; simp [reduce],?_⟩
    convert L.points.neg_mem hv using 1
    ext i
    simp [scale,neg_div]

theorem scale_mem_iff (v : Fin (2*k) → ℤ) :
    L.scale v ∈ L.points ↔ ∀ x ∈ L.words, ∑ i, x i * reduce (L.denom^2) v i = 0 := by
  rw [L.dual]
  constructor
  · rintro h _ ⟨u,rfl,hu⟩
    exact (L.orthogonal_iff u v).mpr (h _ hu)
  intro h x hx
  obtain ⟨u,rfl⟩ := L.scale_surj x hx
  exact (L.orthogonal_iff u v).mp (h _ ⟨u,rfl,hx⟩)

theorem words_dual (y : Fin (2*k) → ZMod (L.denom^2)) :
    y ∈ L.words ↔ ∀ x ∈ L.words, ∑ i, x i * y i = 0 := by
  constructor
  · rintro ⟨v,rfl,hv⟩
    exact (L.scale_mem_iff v).mp hv
  intro h
  let v : Fin (2*k) → ℤ := fun i => (y i).val
  have hv : reduce (L.denom^2) v = y := by ext; simp [reduce,v]
  exact ⟨v,hv,(L.scale_mem_iff v).mpr (hv.symm ▸ h)⟩

theorem reduce_mem (v : Fin (2*k) → ℤ) :
    reduce (L.denom^2) v ∈ L.words ↔ L.scale v ∈ L.points :=
  (L.words_dual _).trans (L.scale_mem_iff v).symm

theorem words_even (x) (hx : x ∈ L.words) :
    (2*(L.denom^2:ℕ):ℤ) ∣ ∑ i, ((x i).val:ℤ)^2 := by
  let v : Fin (2*k) → ℤ := fun i => (x i).val
  have hv : reduce (L.denom^2) v = x := by ext; simp [reduce,v]
  obtain ⟨m,hm⟩ := L.even (L.scale v) ((L.reduce_mem v).mp (hv.symm ▸ hx))
  rw [scale_pair,div_eq_iff (Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne L.denom)))] at hm
  refine ⟨m,?_⟩
  change (∑ i, (v i)^2) = _
  simp only [sq] at hm ⊢
  rw [mul_right_comm (2:ℤ)]
  exact_mod_cast hm

def code : Code (L.denom^2) k where
  words := L.words
  evenMod := by rw [sq]; exact L.denom_even.mul_right _
  dual := L.words_dual
  even := L.words_even

end EvenUnimodular
end RamifiedSiegelSeries.Elliptic
