module

public import RamifiedSiegelSeries.GlobalCuspSeries

/-!
# Action in the distinguished finite place of the global series

First apply the local right-translation average indexed by the integral
double coset. Then sum the resulting section over oriented integral
frames. This computation does not require continuation of the global sum.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Local Matrix GlobalHecke

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {χ : F → ℂ}
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)
    (g : Sp n ℝ) {s : ℂ} (hs : s ∈ domain n)

include hp hm hn hq hs in
theorem globalize_expansion (f : Block n F → ℂ) (a : Fin (n+1) → ℂ)
    (ha : ∀ x ∈ symplecticGroup (Fin n) F, f x = ∑ i, a i * standardSection π χ i x) :
    globalize f g s = ∑ i, a i * cusp π χ i g s := by
  have ht' (v : oriented n) :
      finitePart f v * summand (metric g) s v.val =
      ∑ i, a i * (finitePart (standardSection π χ i) v * summand (metric g) s v.val) := by
    simp only [finitePart,ha _ (cast_symplectic F _),Finset.sum_mul,mul_assoc]
  have hsum (i) (_ : i ∈ Finset.univ) := (cusp_summable hp hm hn hq i g hs).mul_left (a i)
  unfold cusp globalize weighted
  simp_rw [ht']
  rw [Summable.tsum_finsetSum hsum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [tsum_mul_left,mul_left_comm]

variable {p : ℕ} [Fact p.Prime] (e : ZMod p ≃+* Level π 1)
    (hπ : (p:O) = π) (i : Fin (n+1))
include e hπ hp ht hs

theorem global_quadratic (hχ : TameQuadratic π χ) :
    globalize (induced p (standardSection π χ i)) g s =
      ∑ t, Gunji.M p (χ (algebraMap O F π)) (χ (-1)) n i t * cusp π χ t g s :=
  globalize_expansion hp hχ.unitParameter hχ.2.1 hχ.2.2.1 g hs _ _
    (fun _ h => induced_quadratic e hπ hp ht hχ i h)

theorem global_trivial [∀ r, Fintype (Level π r)] (F : Type*) [Field F] [Algebra O F]
    [IsFractionRing O F] (u : ℂ) :
    let χ := centered π (1 : F → ℂ) n u
    globalize (induced p (standardSection π χ i)) g s =
      ∑ t, Gunji.Trivial.M p (χ (algebraMap O F π)) n i t * cusp π χ t g s := by
  intro χ
  exact globalize_expansion hp (Trivial.unitParameter F hp n u) (Trivial.tame F hp n u)
    (fun a ha => by rw [Trivial.unit hp _ _ ha,one_pow]) g hs _ _
    (fun _ h => induced_trivial e hπ hp ht u i h)

end RamifiedSiegelSeries.Spherical
