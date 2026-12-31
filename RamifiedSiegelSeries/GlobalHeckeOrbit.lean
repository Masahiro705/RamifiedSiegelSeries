module

public import RamifiedSiegelSeries.GlobalHecke

/-! # The finite quotient Γ₀(p) ∖ Γ₀(p)τΓ₀(p) and its left cosets -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix

variable {n p : ℕ}

theorem leftOrbit_mul {g h : Block n ℤ} (hh : Gamma p h) :
    leftOrbit p (h*g) = leftOrbit p g := by
  ext x
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨_,hk.mul hh,(Matrix.mul_assoc _ _ _).symm⟩
  · rintro ⟨k,hk,rfl⟩
    let u : symplecticGroup (Fin n) ℤ := ⟨h,hh.1⟩
    have he : (↑(u⁻¹) : Block n ℤ) * h = 1 :=
      congrArg Subtype.val (inv_mul_cancel u)
    refine ⟨k * ↑(u⁻¹),hk.mul hh.inv,?_⟩
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (↑(u⁻¹) : Block n ℤ),he,Matrix.one_mul]

/-- This quotient consists of actual orbits of the integral matrices
in the double coset. -/
def Orbits (p n : ℕ) := {o : Set (Block n ℤ) //
    ∃ g ∈ doubleCoset p n, leftOrbit p g = o}

def toOrbit (S : Sym n (ZMod p)) : Orbits p n :=
  ⟨leftOrbit p (representative S),representative S,
    ⟨_,_,Gamma.one p n,Gamma.upper p (liftSym S),by rw [representative_eq,Matrix.one_mul]⟩,rfl⟩

theorem representative_mem (S : Sym n (ZMod p)) :
    representative S ∈ (toOrbit S).val :=
  ⟨_,Gamma.one p n,(Matrix.one_mul _).symm⟩

variable [NeZero p]

theorem toOrbit_bijective : Function.Bijective (@toOrbit n p) := by
  constructor
  · intro S T h
    have hs := representative_mem S
    rw [h] at hs
    rcases hs with ⟨k,hk,he⟩
    exact orbit_unique (Gamma.one p n) ((Matrix.one_mul _).trans he)
  · rintro ⟨o,g,hg,rfl⟩
    obtain ⟨S,⟨k,hk,rfl⟩,_⟩ := unique_digit hg
    exact ⟨S,Subtype.ext (leftOrbit_mul hk).symm⟩

def orbitEquiv (p n : ℕ) [NeZero p] : Sym n (ZMod p) ≃ Orbits p n :=
  Equiv.ofBijective _ toOrbit_bijective

instance : Fintype (Orbits p n) :=
  Fintype.ofEquiv (Sym n (ZMod p)) (orbitEquiv p n)

theorem card_orbits (p n : ℕ) [NeZero p] : Fintype.card (Orbits p n) = p^(n*(n+1)/2) := by
  rw [← Fintype.card_congr (orbitEquiv p n),card_sym,ZMod.card]

def canonical (o : Orbits p n) := representative ((orbitEquiv p n).symm o)

theorem canonical_mem (o : Orbits p n) : canonical o ∈ o.val := by
  have h : canonical o ∈ (orbitEquiv p n ((orbitEquiv p n).symm o)).val :=
    representative_mem _
  rwa [Equiv.apply_symm_apply] at h

/-- Replace any system of representatives by the explicit upper digits. -/
theorem sum_orbits (r : Orbits p n → Block n ℤ) (hr : ∀ o, r o ∈ o.val)
    (f : Block n ℤ → ℂ) (hf : ∀ k, Gamma p k → ∀ S : Sym n (ZMod p),
      f (k * representative S) = f (representative S)) :
    ∑ o, f (r o) = ∑ S : Sym n (ZMod p), f (representative S) := by
  rw [← Equiv.sum_comp (orbitEquiv p n) (fun o => f (r o))]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : r (orbitEquiv p n S) ∈ leftOrbit p (representative S) := hr (orbitEquiv p n S)
  obtain ⟨k,hk,he⟩ := h
  rw [he,hf _ hk]

end RamifiedSiegelSeries.GlobalHecke
