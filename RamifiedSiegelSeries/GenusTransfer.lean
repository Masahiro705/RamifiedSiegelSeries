module

public import RamifiedSiegelSeries.GenusLocal

/-!
# The genus in the fixed standard rational space

Local equivalence means equivalence by an ambient orthogonal map
carrying one integral span onto the other. At infinity the ambient
quadratic space is fixed. We recover full rank, integrality, evenness,
and unimodularity over ℚ from the finite places.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.EvenUnimodular
open Finset PadicSpan
open scoped Classical

variable {k : ℕ} (D : AddSubgroup (RationalSpace k))

theorem local_global_mem (F : FrameData D) (y : RationalSpace k) :
    y ∈ D ↔ ∀ (p : ℕ) [Fact p.Prime], embed p y ∈ span D p := by
  refine ⟨fun h p _ => embed_mem D p h,fun h => ?_⟩
  have hc (i : Fin (Module.finrank ℤ D)) :
      ∃ n : ℤ, rationalPair y (F.dual i) = n := by
    apply global_integral
    intro p _
    rw [← embed_dot]
    refine dot_mem D p _ ?_ (h p)
    intro x hx
    rw [embed_dot]
    exact integral_of_rat _ _ ⟨_,F.dual_apply ⟨x,hx⟩ i⟩
  choose n hn using hc
  have he : y = ∑ i, n i • (F.basis i).val := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    simp only [zsmul_eq_mul,← hn]
    simpa only [Rat.cast_id,rationalPair] using (F.reconstruct y j).symm
  rw [he]
  exact D.sum_mem fun i _ => D.zsmul_mem (F.basis i).property _

variable (L : EvenUnimodular k)

def InGenus : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ g : Space k p ≃ₗ[ℚ_[p]] Space k p,
    (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧ (∀ x, x ∈ span D p ↔ g x ∈ span L.points p)

theorem inGenus_refl : InGenus L.points L :=
  fun _ _ => ⟨LinearEquiv.refl _ _,fun _ _ => rfl,fun _ => Iff.rfl⟩

theorem inGenus_integral (h : InGenus D L) : Integral D := by
  intro x hx y hy
  apply global_integral
  intro p _
  obtain ⟨g,hg,hs⟩ := h p
  rw [← embed_dot,← hg]
  exact dot_integral _ _ L.data.integral ((hs _).mp (embed_mem D p hx))
    ((hs _).mp (embed_mem D p hy))

theorem inGenus_even (h : InGenus D L) (x) (hx : x ∈ D) :
    ∃ m : ℤ, rationalPair x x = 2*m := by
  have he : ∃ m : ℤ, rationalPair x x / 2 = m := by
    apply global_integral
    intro p _
    obtain ⟨g,hg,hs⟩ := h p
    rw [Rat.cast_div,Rat.cast_ofNat,← embed_dot,← hg]
    exact dot_even _ L ((hs _).mp (embed_mem D p hx))
  obtain ⟨m,hm⟩ := he
  exact ⟨m,by linarith⟩

theorem inGenus_span (h : InGenus D L) :
    Submodule.span ℚ (D : Set (RationalSpace k)) = ⊤ := by
  by_contra hn
  obtain ⟨f,hf,hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let y : RationalSpace k := fun i => f (axis i)
  have he (x) : rationalPair x y = f x := dual_functional f x
  have hzero (u) (hu : u ∈ span D 2) : u ⬝ᵥ embed 2 y = 0 := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x,hx,rfl⟩ := hu
      rw [embed_dot,he,LinearMap.mem_ker.mp (hle (Submodule.subset_span hx)),Rat.cast_zero]
    | zero => simp
    | add u v _ _ hu hv => rw [add_dotProduct,hu,hv,add_zero]
    | smul a v _ hv => rw [smul_dotProduct,hv,smul_zero]
  obtain ⟨g,hg,hs⟩ := h 2
  have hy : g (embed 2 y) = 0 := by
    funext i
    let z := embed 2 (L.data.v i).val
    have hz : z ∈ span L.points 2 := embed_mem _ 2 (L.data.v i).property
    have hp := hzero (g.symm z) ((hs _).mpr (by simpa using hz))
    rw [← hg,g.apply_symm_apply] at hp
    have hne : (L.data.n:ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr L.data.ne
    apply mul_left_cancel₀ hne
    simpa [z,embed,dotProduct,FrameData.v_apply,ite_mul,apply_ite Rat.cast] using hp
  have hy' : y = 0 := by
    have ht := g.injective (hy.trans (map_zero g).symm)
    funext i
    have hi := congrFun ht i
    simpa [embed] using hi
  apply hf
  apply LinearMap.ext
  intro x
  rw [← he,hy']
  simp [rationalPair]

theorem inGenus_dual (h : InGenus D L) (F : FrameData D) (y : RationalSpace k) :
    y ∈ D ↔ ∀ x ∈ D, ∃ m : ℤ, rationalPair x y = m := by
  refine ⟨fun hy x hx => F.integral _ hx _ hy,fun hy => ?_⟩
  rw [local_global_mem D F]
  intro p _
  obtain ⟨g,hg,hs⟩ := h p
  apply (hs _).mpr
  apply selfdual p L
  intro u hu
  obtain ⟨v,rfl⟩ := g.surjective u
  rw [hg]
  refine dot_mem D p _ ?_ ((hs v).mpr hu)
  intro x hx
  rw [embed_dot]
  exact integral_of_rat _ _ (hy x hx)


theorem inGenus_full (h : InGenus D L) : Full D := by
  obtain ⟨n,hn,_,he⟩ := exists_frame_of_span _ (inGenus_span D L h)
  exact ⟨n,hn,he⟩

theorem inGenus_isSelfDual (h : InGenus D L) (y : RationalSpace k) :
    y ∈ D ↔ ∀ x ∈ D, ∃ m : ℤ, rationalPair x y = m := by
  obtain ⟨n,hn,he⟩ := inGenus_full D L h
  exact inGenus_dual D L h ⟨n,hn,he,inGenus_integral D L h⟩ y

def ofGenus (h : InGenus D L) : EvenUnimodular k where
  points := D
  dual := inGenus_isSelfDual D L h
  even := inGenus_even D L h

theorem inGenus_hasSum_E (h : InGenus D L) (hk : k = 4 ∨ k = 8)
    (z : UpperHalfPlane) :
    HasSum (fun v : D => term z v.val) (ModularForm.E (by omega : 3 ≤ k) z) :=
  (ofGenus D L h).hasSum_E hk z

end RamifiedSiegelSeries.Elliptic.EvenUnimodular
