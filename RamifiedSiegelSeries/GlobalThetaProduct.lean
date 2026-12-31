module

public import RamifiedSiegelSeries.GlobalTheta

/-!
# Direct sums and theta identities for Construction A

The complete weight enumerator is multiplicative under orthogonal sum,
hence so is the theta series. This argument works in all dimensions.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Binary UpperHalfPlane ModularForm
open scoped Classical Topology

theorem enumerator_block {m n : ℕ} (C : AddSubgroup (Word m)) (D : AddSubgroup (Word n))
    (f : ZMod 2 → ℂ) :
    enumerator (block C D) f = enumerator C f * enumerator D f := by
  unfold enumerator
  rw [← (blockEquiv C D).symm.sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∏ i, f (Fin.append x.val y.val i)) = _
  rw [Fin.prod_univ_add]
  simp

theorem enumerator_ofLength {d k : ℕ} (h : d = 2*k) (C : AddSubgroup (Word d))
    (he : ∀ x ∈ C, 4 ∣ wt x)
    (hd : ∀ y, y ∈ C ↔ ∀ x ∈ C, ∑ i, x i * y i = 0)
    (hc : Nat.card C = 2^k) (f : ZMod 2 → ℂ) :
    enumerator (TypeII.ofLength h C he hd hc).code f = enumerator C f := by
  subst d
  rfl

theorem enumerator_directSum {k l : ℕ} (C : TypeII k) (D : TypeII l)
    (f : ZMod 2 → ℂ) :
    enumerator (C.directSum D).code f = enumerator C.code f * enumerator D.code f := by
  rw [TypeII.directSum,enumerator_ofLength,enumerator_block]

theorem codeTheta_directSum {k l : ℕ} (C : TypeII k) (D : TypeII l) (z : ℍ) :
    codeTheta (C.directSum D) z = codeTheta C z * codeTheta D z :=
  enumerator_directSum C D (bit z)

theorem codeTheta_hamming8Pair (z : ℍ) :
    codeTheta hamming8Pair z = codeTheta hamming8 z ^ 2 := by
  rw [hamming8Pair,codeTheta_directSum,sq]


/-- The weight-eight Eisenstein series is the square of the weight-four
one, by the theta series of the direct sum of two Hamming codes. -/
theorem E₈_eq_E₄_sq (z : ℍ) : E (by decide : 3 ≤ 8) z = E₄ z ^ 2 := by
  have h := codeTheta_hamming8Pair z
  rw [codeTheta_eq_E _ (Or.inr rfl),codeTheta_eq_E _ (Or.inl rfl)] at h
  exact h

theorem rank_sixteen_E₄_sq (C : TypeII 8) (z : ℍ) :
    HasSum (fun v : CodeLattice C => latticeTerm z v.val) (E₄ z ^ 2) := by
  rw [← E₈_eq_E₄_sq]
  exact latticeTheta_eq_E C (Or.inr rfl) z

theorem rank_sixteen_product (C : TypeII 8) (D : TypeII 4) (z : ℍ) :
    (∑' v : CodeLattice C, latticeTerm z v.val) =
      (∑' v : CodeLattice D, latticeTerm z v.val) ^ 2 := by
  rw [(rank_sixteen_E₄_sq C z).tsum_eq,(latticeTheta_eq_E D (Or.inl rfl) z).tsum_eq]

end RamifiedSiegelSeries.Elliptic
