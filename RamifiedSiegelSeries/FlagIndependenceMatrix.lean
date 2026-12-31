module

public import RamifiedSiegelSeries.FlagIndependence
public import RamifiedSiegelSeries.GlobalSiegelCompletion

/-!
# A finite set of points detecting the Eisenstein family

Three fixed points on the cusp rays give a generically nonsingular
evaluation matrix. They are chosen only once, at s = 2. Continuation
of its determinant gives nonsingularity on a punctured neighborhood of
every complex point.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.CuspLimit
open Matrix Finset Filter Topology Local

private theorem det_limit {M : ℕ → Matrix (Fin 3) (Fin 3) ℂ}
    (h : ∀ i j, Tendsto (fun t => M t i j) atTop (𝓝 (if i = j then 1 else 0))) :
    Tendsto (fun t => (M t).det) atTop (𝓝 1) := by
  have h' (i j k : Fin 3) := ((h 0 i).mul (h 1 j)).mul (h 2 k)
  have ht := (((((h' 0 1 2).sub (h' 0 2 1)).sub (h' 1 0 2)).add (h' 1 2 0)).add
    (h' 2 0 1)).sub (h' 2 1 0)
  simpa [det_fin_three] using ht

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}
    (V : Fin (2+1) → Sp 2 ℝ → ℂ → ℂ)
    (hm : ∀ i g, Meromorphic (V i g))
    (hinit : ∀ i g {s : ℂ}, s ∈ domain₂ → V i g s = levelSeries p ω i g s)
    (hω : PrimeCharacter p ω) (he : ω (-1) = 1)

def sample (t : ℕ) (s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j i => V i (cuspRay j t) s

include hinit hω he in
theorem exists_sample : ∃ t, (sample V t 2).det ≠ 0 := by
  let M := fun t => (scale 2 t:ℂ)^(-(2:ℂ)) • sample V t 2
  have h₂ : (2:ℂ) ∈ domain₂ := by norm_num [domain₂]
  have h : Tendsto (fun t => (M t).det) atTop (𝓝 1) := by
    apply det_limit
    intro i j
    simp only [M,sample,hinit _ _ h₂]
    exact leading_two hω he h₂ j i
  obtain ⟨t,ht⟩ := (h.eventually_ne one_ne_zero).exists
  unfold M at ht
  rw [Matrix.det_smul] at ht
  exact ⟨t,right_ne_zero_of_mul ht⟩

include hinit hω in
theorem sample_continuous (t : ℕ) :
    ContinuousAt (fun z => (sample V t z).det) 2 := by
  have hu : IsOpen domain₂ := isOpen_lt continuous_const Complex.continuous_re
  have h₂ := hu.mem_nhds (x := (2:ℂ)) (by norm_num [domain₂])
  have h (i j : Fin 3) : ContinuousAt (fun z => sample V t z i j) 2 := by
    have h' := (cusp_diff_two PadicInt.irreducible_p hω.unitParameter hω.tame hω.square
      j (cuspRay i t)).continuousOn.continuousAt h₂
    refine h'.congr ?_
    filter_upwards [h₂] with z hz
    exact ((hinit j _ hz).trans (levelSeries_cusp hω _ _ z)).symm
  simp only [det_fin_three]
  fun_prop

include hm in
theorem sample_meromorphic (t : ℕ) : Meromorphic (fun z => (sample V t z).det) := by
  simp only [sample,det_fin_three,of_apply]
  fun_prop

include hm hinit hω he in
theorem sample_germ :
    ∃ t, ∀ s : ℂ, ∀ᶠ z in 𝓝[≠] s, (sample V t z).det ≠ 0 := by
  obtain ⟨t,ht⟩ := exists_sample V hinit hω he
  have hd := sample_meromorphic V hm t
  refine ⟨t,fun s => (hd s).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_⟩
  intro hz
  have hz' := hd.meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ s) (Set.mem_univ 2) (meromorphicOrderAt_eq_top_iff.mpr hz)
  have hn := ((sample_continuous V hinit hω t).tendsto.eventually_ne ht).filter_mono
    (nhdsWithin_le_nhds (s := {2}ᶜ))
  obtain ⟨z,hz₀,hz₁⟩ := ((meromorphicOrderAt_eq_top_iff.mp hz').and hn).exists
  exact hz₁ hz₀

end RamifiedSiegelSeries.Spherical.CuspLimit
