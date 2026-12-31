module

public import RamifiedSiegelSeries.GlobalHeckeRepresentatives
public import RamifiedSiegelSeries.TrivialBasis

/-!
# The explicit U(p) eigensections

The finite changes of basis act on actual sections. Every resulting
section is nonzero on at least one Weyl representative, has the asserted
eigenvalue for the integral orbit average, and admits the explicit inverse
change of basis. The quadratic and trivial characters use different bases.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix Finset

variable {n p : ℕ} {F : Type*} [Field F]

def mix (B : Gunji.Square n) (f : Fin (n+1) → Block n F → ℂ)
    (i : Fin (n+1)) (g : Block n F) : ℂ := ∑ j, B i j * f j g

omit [Field F] in
theorem mix_mul (A B : Gunji.Square n) (f : Fin (n+1) → Block n F → ℂ)
    (i : Fin (n+1)) (g : Block n F) :
    mix A (mix B f) i g = mix (A*B) f i g := by
  simp only [mix,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]

theorem induced_mix [NeZero p] (B : Gunji.Square n) (f : Fin (n+1) → Block n F → ℂ)
    (i : Fin (n+1)) (g : Block n F) :
    induced p (mix B f i) g = ∑ j, B i j * induced p (f j) g := by
  simp only [induced,mix,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [sum_comm]

structure EigenSections (p : ℕ) [NeZero p] (d : Fin (n+1) → ℂ) (B C : Gunji.Square n)
    (f : Fin (n+1) → Block n F → ℂ) : Prop where
  nonzero : ∀ i, ∃ t : Fin (n+1), mix B f i (weyl F t) ≠ 0
  action : ∀ i g, g ∈ symplecticGroup (Fin n) F →
    induced p (mix B f i) g = d i * mix B f i g
  recover : ∀ i g, mix C (mix B f) i g = f i g

variable {O : Type*} [CommRing O] [Algebra O F] [IsDomain O]
    [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} {χ : F → ℂ}

theorem eigenSections [NeZero p] (hp : Irreducible π)
    {f : Fin (n+1) → Block n F → ℂ} (hs : ∀ i, StandardSection π χ i (f i))
    {M B C : Gunji.Square n} {d : Fin (n+1) → ℂ}
    (hm : ∀ i g, g ∈ symplecticGroup (Fin n) F → induced p (f i) g = mix M f i g)
    (he : B*M = diagonal d * B) (hi : B*C = 1) :
    EigenSections p d B C f where
  nonzero i := by
    by_contra! hz
    have h (t : Fin (n+1)) : B i t = 0 := by
      have hv (j : Fin (n+1)) := (hs j).weyl_apply hp t
      simp_rw [weyl_map] at hv
      simpa [mix,hv] using hz t
    have h' := congrArg (fun A => A i i) hi
    simp [Matrix.mul_apply,h] at h'
  action i g hg := by
    rw [induced_mix]
    simp_rw [fun j => hm j g hg]
    change mix B (mix M f) i g = _
    rw [mix_mul,he,← mix_mul]
    simp [mix,Matrix.diagonal_apply]
  recover i g := by
    rw [mix_mul,mul_eq_one_comm.mp hi]
    simp [mix,Matrix.one_apply]

variable [Fact p.Prime] (e : ZMod p ≃+* Level π 1) (hπ : (p:O) = π)
    (hp : Irreducible π) (ht : IsUnit (2:O))

include e hπ hp ht in
theorem eigen_quadratic (hχ : TameQuadratic π χ)
    (hs : Gunji.Simple p (χ (algebraMap O F π)) n) :
    let X := χ (algebraMap O F π)
    EigenSections p (Gunji.eigen p X n) (Gunji.B p X (χ (-1)) n) (Gunji.C p X (χ (-1)) n)
      (standardSection π χ) := by
  have hg : Gunji.Good (p:ℂ) := by simpa [ZMod.card] using good_card (K := ZMod p)
  exact eigenSections hp (standardSection_tame hp hχ)
    (fun i _ h => induced_quadratic e hπ hp ht hχ i h)
    (Gunji.B_mul_M _ hg hs) (Gunji.B_mul_C _ hs)

include e hπ hp ht in
theorem eigen_trivial [∀ r, Fintype (Level π r)] (s : ℂ)
    (hs : Gunji.Trivial.Generic p (centered π (1 : F → ℂ) n s (algebraMap O F π)) n) :
    let χ := centered π (1 : F → ℂ) n s
    let X := χ (algebraMap O F π)
    EigenSections p (Gunji.eigen p X n) (Gunji.Trivial.B p X n) (Gunji.Trivial.C p X n)
      (standardSection π χ) := by
  have hg : Gunji.Good (p:ℂ) := by simpa [ZMod.card] using good_card (K := ZMod p)
  exact eigenSections hp (Trivial.standard F hp s)
    (fun i _ h => induced_trivial e hπ hp ht s i h)
    (Gunji.Trivial.B_mul_M hg (hs.1.simple hg)) (Gunji.Trivial.B_mul_C hg hs)

end RamifiedSiegelSeries.GlobalHecke
