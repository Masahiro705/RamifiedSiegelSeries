module

public import RamifiedSiegelSeries.GunjiProduct
public import RamifiedSiegelSeries.GunjiDensity
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Chinese remaindering for finite representation numbers

A common matrix and coefficient over the global ring determine their
reductions at each modulus. The representation count and its normalization
both factor over any finite family of pairwise comaximal ideals. For a
factor identified with a local quotient the corresponding density can
be replaced by the finite strata or by the partition expansion.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion
open scoped Classical

variable {n : ℕ} {R : Type*} [CommRing R]

section Pair
variable {I J : Ideal R} [Fintype (R ⧸ I)] [Fintype (R ⧸ J)] [Fintype (R ⧸ I * J)]
    (hc : IsCoprime I J) (b : R) (C : Matrix (Fin n) (Fin n) R) (a : ℕ)

include hc

theorem gunjiCount_crt :
    gunjiCount (Ideal.Quotient.mk (I*J) b) (C.map (Ideal.Quotient.mk (I*J))) a =
    gunjiCount (Ideal.Quotient.mk I b) (C.map (Ideal.Quotient.mk I)) a *
      gunjiCount (Ideal.Quotient.mk J b) (C.map (Ideal.Quotient.mk J)) a := by
  rw [gunjiCount_equiv (Ideal.quotientMulEquivQuotientProd I J hc),gunjiCount_prod]
  rfl

theorem gunjiDensity_crt :
    gunjiDensity (Ideal.Quotient.mk (I*J) b) (C.map (Ideal.Quotient.mk (I*J))) a =
    gunjiDensity (Ideal.Quotient.mk I b) (C.map (Ideal.Quotient.mk I)) a *
      gunjiDensity (Ideal.Quotient.mk J b) (C.map (Ideal.Quotient.mk J)) a := by
  rw [gunjiDensity_equiv (Ideal.quotientMulEquivQuotientProd I J hc),gunjiDensity_prod]
  rfl

end Pair

section Family
variable {ι : Type*} [Fintype ι] (I : ι → Ideal R)
    (hc : Pairwise (fun i j => IsCoprime (I i) (I j)))
    (b : R) (C : Matrix (Fin n) (Fin n) R) (a : ℕ)

include hc

private theorem prod_eq_inf : (∏ i, I i) = ⨅ i, I i := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun _ _ _ _ hij => hc hij)]
  simp

section
variable [∀ i, Fintype (R ⧸ I i)] [Fintype (R ⧸ (∏ i, I i))]

theorem gunjiCount_crt_pi :
    gunjiCount (Ideal.Quotient.mk (∏ i, I i) b) (C.map (Ideal.Quotient.mk (∏ i, I i))) a =
      ∏ i, gunjiCount (Ideal.Quotient.mk (I i) b) (C.map (Ideal.Quotient.mk (I i))) a := by
  let e := (Ideal.quotEquivOfEq (prod_eq_inf I hc)).trans
    (Ideal.quotientInfRingEquivPiQuotient I hc)
  rw [gunjiCount_equiv e,gunjiCount_pi]
  rfl

theorem gunjiDensity_crt_pi :
    gunjiDensity (Ideal.Quotient.mk (∏ i, I i) b) (C.map (Ideal.Quotient.mk (∏ i, I i))) a =
      ∏ i, gunjiDensity (Ideal.Quotient.mk (I i) b) (C.map (Ideal.Quotient.mk (I i))) a := by
  let e := (Ideal.quotEquivOfEq (prod_eq_inf I hc)).trans
    (Ideal.quotientInfRingEquivPiQuotient I hc)
  rw [gunjiDensity_equiv e,gunjiDensity_pi]
  rfl

/-- Independent prescriptions of the line coefficient and of every matrix
entry have simultaneous global lifts. -/
theorem exists_gunjiDensity_crt (u : ∀ i, R ⧸ I i)
    (D : ∀ i, Matrix (Fin n) (Fin n) (R ⧸ I i)) :
    ∃ (b : R) (C : Matrix (Fin n) (Fin n) R),
      (∀ i, Ideal.Quotient.mk (I i) b = u i) ∧
      (∀ i, C.map (Ideal.Quotient.mk (I i)) = D i) ∧
      gunjiDensity (Ideal.Quotient.mk (∏ i, I i) b) (C.map (Ideal.Quotient.mk (∏ i, I i))) a =
        ∏ i, gunjiDensity (u i) (D i) a := by
  obtain ⟨b,hb⟩ := Ideal.pi_quotient_surjective (I := I) hc u
  choose c h using fun j k => Ideal.pi_quotient_surjective (I := I) hc (fun i => D i j k)
  let C := Matrix.of c
  have he (i) : C.map (Ideal.Quotient.mk (I i)) = D i := Matrix.ext fun j k => h j k i
  refine ⟨b,C,hb,he,?_⟩
  rw [gunjiDensity_crt_pi I hc]
  exact prod_congr rfl fun i _ => by rw [he i,show Ideal.Quotient.mk (I i) b = u i from hb i]

end

/-- In particular this applies to arbitrary powers of distinct maximal ideals. -/
theorem gunjiDensity_crt_powers (d : ι → ℕ)
    [∀ i, Fintype (R ⧸ (I i)^(d i))] [Fintype (R ⧸ (∏ i, (I i)^(d i)))] :
    gunjiDensity (Ideal.Quotient.mk (∏ i, (I i)^(d i)) b)
        (C.map (Ideal.Quotient.mk (∏ i, (I i)^(d i)))) a =
      ∏ i, gunjiDensity (Ideal.Quotient.mk ((I i)^(d i)) b)
        (C.map (Ideal.Quotient.mk ((I i)^(d i)))) a :=
  gunjiDensity_crt_pi (fun i => (I i)^(d i)) (fun _ _ hij => (hc hij).pow) b C a

omit hc in
theorem gunjiDensity_crt_maximal_powers [∀ i, (I i).IsMaximal]
    (hi : Function.Injective I) (d : ι → ℕ)
    [∀ i, Fintype (R ⧸ (I i)^(d i))] [Fintype (R ⧸ (∏ i, (I i)^(d i)))] :
    gunjiDensity (Ideal.Quotient.mk (∏ i, (I i)^(d i)) b)
        (C.map (Ideal.Quotient.mk (∏ i, (I i)^(d i)))) a =
      ∏ i, gunjiDensity (Ideal.Quotient.mk ((I i)^(d i)) b)
        (C.map (Ideal.Quotient.mk ((I i)^(d i)))) a :=
  gunjiDensity_crt_powers I (fun _ _ hij => Ideal.isCoprime_of_isMaximal (hi.ne hij)) b C a d

end Family

section LocalFactor
variable {I J : Ideal R} [Fintype (R ⧸ I)] [Fintype (R ⧸ J)] [Fintype (R ⧸ I * J)]
    {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {χ : F → ℂ} {ψ : AddChar F ℂ} [∀ k, Fintype (Level π k)] {r : ℕ}
    (hc : IsCoprime I J) (b : R) (C : Matrix (Fin n) (Fin n) R)
    (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (hχ : TameQuadratic π χ) (a : ℕ)
    (hv : (χ (algebraMap O F π))⁻¹ = (Nat.card (Level π 1) : ℂ)⁻¹ ^ (a+1))

include hc hp ht hχ hv

theorem gunjiDensity_crt_partials (e : (R ⧸ I) ≃+* Level π r)
    (hb : e (Ideal.Quotient.mk I b) = residue π r π)
    (D : Matrix (Fin n) (Fin n) O)
    (hC : (C.map (Ideal.Quotient.mk I)).map e = reduceMatrix π r D) :
    gunjiDensity (Ideal.Quotient.mk (I*J) b) (C.map (Ideal.Quotient.mk (I*J))) a =
      (∑ t, gunjiPartial (hψ.level r) (residue π r π) (reduceMatrix π r D) a t) *
        gunjiDensity (Ideal.Quotient.mk J b) (C.map (Ideal.Quotient.mk J)) a := by
  rw [gunjiDensity_crt hc,gunjiDensity_equiv e,hb,hC,gunjiDensity_sum_partials hp ht hψ hχ a hv]

/-- Evaluate one ramified local factor of the finite global density at
a level above every diagonal valuation. -/
theorem gunjiDensity_crt_partition {p : Params} (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1))
    (hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T)
    (e : (R ⧸ I) ≃+* Level π (r+1))
    (hb : e (Ideal.Quotient.mk I b) = residue π (r+1) π)
    (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i)) (hm : ∀ i, A i ≤ r)
    (hC : (C.map (Ideal.Quotient.mk I)).map e =
      reduceMatrix π (r+1) (diagonal (diagonalData π A α))) :
    gunjiDensity (Ideal.Quotient.mk (I*J) b) (C.map (Ideal.Quotient.mk (I*J))) a =
      generating p (A ∘ Tuple.sort A) (signs χ α ∘ Tuple.sort A) (rankOneGauss hψ χ (-1)) *
        gunjiDensity (Ideal.Quotient.mk J b) (C.map (Ideal.Quotient.mk J)) a := by
  rw [gunjiDensity_crt hc,gunjiDensity_equiv e,hb,hC,
    gunjiDensity_partition hp ht hψ hχ a hv hq hg hpi A α hα hm (Tuple.sort A)
      (almostMonotone_of_monotone (Tuple.monotone_sort A))]

end LocalFactor
end RamifiedSiegelSeries.Local
