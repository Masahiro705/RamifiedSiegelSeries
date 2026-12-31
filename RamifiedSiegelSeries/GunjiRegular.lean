module

public import RamifiedSiegelSeries.GunjiLocal
public import RamifiedSiegelSeries.FrickeFactors

/-!
# Generic regularity of the spectral parameters

At every point, the eigenvalue collisions and the zeros of the terminating
denominators can be avoided simultaneously on a punctured neighborhood.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Filter
open scoped Topology

theorem gunji_generic {O : Type*} [CommRing O] {π : O} [Finite (Level π 1)]
    (hm : 1 < Nat.card (Level π 1)) (n : ℕ) (s : ℂ) :
    let q : ℝ := Nat.card (Level π 1)
    ∀ᶠ t in 𝓝[≠] s,
      let X := (q:ℂ)^(t + ((n:ℂ)+1)/2)
      let u := spectralU π t
      X ≠ 0 ∧ X^2 = (q:ℂ)^(n+1) * u ∧
      (q:ℂ)^(-t + ((n:ℂ)+1)/2) = (q:ℂ)^(n+1)/X ∧
      (∀ k : ℕ, k ≤ 2*n+2 → X^2 ≠ (q:ℂ)^k) ∧
      Full.Regular q (u*q/(q:ℂ)^n) n ∧
      (∀ k : Fin (n+1), cPoch ((q:ℂ)^2) (q/((q:ℂ)^n*u)) k.val ≠ 0) := by
  let q : ℝ := Nat.card (Level π 1)
  have hq : 1 < q := by unfold q; exact_mod_cast hm
  have he : ∀ᶠ t in 𝓝[≠] s, ∀ k : Fin (2*n+3),
      (q:ℂ)^(n+1)*spectralU π t ≠ (q:ℂ)^k.val := by
    refine eventually_all.mpr fun k => ?_
    filter_upwards [cPoch_spectralU_ne hm s ((q:ℂ)^k.val/(q:ℂ)^(n+1)) 1 1] with t h
    intro hx
    have hn := mul_ne_zero (pow_ne_zero (n+1) (Full.nz hq)) (spectralU_ne_zero π t)
    apply h
    rw [div_div,← hx,div_self hn]
    simp [cPoch,Normalization.poch]
  filter_upwards [he,polynomial_ne_zero_punctured hm (badParameters_ne hq n) s,
    ratio_spectralU_ne hm q n s] with t ht hb hd
  have hX : ((q:ℂ)^(t + ((n:ℂ)+1)/2))^2 = (q:ℂ)^(n+1) * spectralU π t := by
    simpa [q,gunjiX,center] using gunjiX_sq π (t + ((n:ℂ)+1)/2) n
  have hy : (q:ℂ)^(-t + ((n:ℂ)+1)/2) = (q:ℂ)^(n+1)/(q:ℂ)^(t + ((n:ℂ)+1)/2) := by
    rw [show -t + ((n:ℂ)+1)/2 = (n:ℂ)+1-(t+((n:ℂ)+1)/2) by ring]
    simpa only [q,Complex.ofReal_natCast,gunjiX] using gunjiX_reflect π (t + ((n:ℂ)+1)/2) n
  have hz : spectralVar π t ≠ 0 := gunjiX_ne_zero π (-t)
  refine ⟨Complex.cpow_ne_zero_iff.mpr (.inl (Full.nz hq)),hX,hy,?_,
    regular_of_eval hz hb,fun k => (hd k).1⟩
  intro k hk
  rw [hX]
  exact ht ⟨k,by omega⟩

end RamifiedSiegelSeries.Local
