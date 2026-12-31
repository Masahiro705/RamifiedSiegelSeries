module

public import RamifiedSiegelSeries.GlobalHeckePermutation
public import RamifiedSiegelSeries.DeterminantBound

/-!
# The induced section attached to the integral U(p) correspondence

After a right level translation one reindexes the digits and conjugates
an integral matrix with upper-right block divisible by π. In this operation
the lower determinant is unchanged modulo π. The proof works for every
inducing character satisfying the stated level-one law.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix

variable {n p : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} (e : ZMod p ≃+* Level π 1) {χ : F → ℂ} {f : Block n F → ℂ}
    {A B C D : Matrix (Fin n) (Fin n) O}

theorem digit_conj_mem [IsDomain O] (hp : Irreducible π)
    (hk : fromBlocks A (π • B) C D ∈ symplecticGroup (Fin n) O) :
    fromBlocks A B (π • C) D ∈ symplecticGroup (Fin n) O := by
  simp only [SymplecticGroup.fromBlocks_mem_iff,transpose_smul,Matrix.mul_smul,
    Matrix.smul_mul] at hk ⊢
  exact ⟨congrArg (π • ·) hk.1,(smul_right_inj hp.ne_zero).mp hk.2.1,hk.2.2⟩

theorem normalized_as_similitude (hπ : (p:O) = π) (hu : algebraMap O F π ≠ 0)
    (x : Block n F) (S : Sym n (ZMod p)) :
    normalized p x (representative S) = similitude (Units.mk0 _ hu)⁻¹
      (x * (digitUpper O S).map (algebraMap O F)) := by
  rw [normalized_rep hπ hu,similitude_mul]
  simp [digitUpper,fromBlocks_map,similitude_blocks,unipotent,fractionSym]

variable [IsDomain O]

include e in
theorem conjugate_right (hp : Irreducible π) (hu : algebraMap O F π ≠ 0)
    (hf : RamifiedSection π 1 χ f) {k : Block n O} (hk : k ∈ symplecticGroup (Fin n) O)
    (hb : (digitMap e).mapMatrix k.toBlocks₁₂ = 0) (x : Block n F) :
    f (x * similitude (Units.mk0 _ hu)⁻¹ (k.map (algebraMap O F))) =
      χ (algebraMap O F k.toBlocks₂₂.det) * f x := by
  have hd (i j) : π ∣ k.toBlocks₁₂ i j :=
    (digitMap_zero e _).mp (congrArg (fun M => M i j) hb)
  choose E hE using hd
  have he : k.toBlocks₁₂ = π • Matrix.of E := Matrix.ext hE
  rw [← fromBlocks_toBlocks k,he] at hk
  have h := digit_conj_mem hp hk
  have hl (i j) : π^1 ∣ (π • k.toBlocks₂₁) i j := by rw [pow_one]; exact dvd_mul_right _ _
  rw [← hf.2.2 _ _ _ _ h hl x]
  congr 2
  conv_lhs => rw [← fromBlocks_toBlocks k,he]
  rw [fromBlocks_map,fromBlocks_map,similitude_blocks,map_smul_algebra,map_smul_algebra]
  rw [fromBlocks_inj,inv_inv]
  refine ⟨rfl,?_,rfl,rfl⟩
  change (algebraMap O F π)⁻¹ • (algebraMap O F π • _) = _
  rw [smul_smul,inv_mul_cancel₀ hu,one_smul]

omit [IsDomain O] in
theorem det_digit_congr (hc : ∀ i j, π ∣ C i j) (S T : Sym n (ZMod p)) :
    π ∣ (digitOpposite O T * (fromBlocks A B C D * digitUpper O S)).toBlocks₂₂.det - D.det := by
  have he : (residue π 1).mapMatrix C = 0 :=
    Matrix.ext fun i j => (residue_zero_iff _ _ _).mpr (by rw [pow_one]; exact hc i j)
  rw [← pow_one π]
  apply (residue_eq_iff π 1 _ _).mp
  rw [digitOpposite,digitUpper,fromBlocks_multiply,fromBlocks_multiply,toBlocks_fromBlocks₂₂,
    RingHom.map_det,RingHom.map_det]
  simp only [Matrix.zero_mul,Matrix.one_mul,Matrix.mul_one,zero_add,map_add,map_mul,he]

/-- The orbit average acts on sections by normalized right translation. -/
def induced (p : ℕ) [NeZero p] (f : Block n F → ℂ) (x : Block n F) : ℂ :=
  (∑ o : Orbits p n, f (normalized p x (canonical o))) / (Fintype.card (Orbits p n) : ℂ)

theorem induced_sum [NeZero p] (f : Block n F → ℂ) (x : Block n F) :
    induced p f x = (∑ S : Sym n (ZMod p), f (normalized p x (representative S))) /
      (Fintype.card (Orbits p n) : ℂ) := by
  rw [induced,← Equiv.sum_comp (orbitEquiv p n) (fun o => f (normalized p x (canonical o)))]
  simp [canonical]

variable [IsLocalRing O] [IsFractionRing O F] [NeZero p]
    (hπ : (p:O) = π) (hp : Irreducible π) (hm : UnitParameter O χ)
    (hf : RamifiedSection π 1 χ f)

include e hπ hp hm hf in
theorem induced_right (hk : fromBlocks A B C D ∈ symplecticGroup (Fin n) O)
    (hc : ∀ i j, π ∣ C i j) (x : Block n F) :
    induced p f (x * (fromBlocks A B C D).map (algebraMap O F)) =
      χ (algebraMap O F D.det) * induced p f x := by
  have hu := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  obtain ⟨E,hE⟩ := level_permutation e hp hk hc
  rw [induced_sum,induced_sum,← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv E _ _ fun S => ?_
  have h := mul_mem (digitOpposite_mem O (E S)) (mul_mem hk (digitUpper_mem O S))
  have he := char_unit_congr hm (fun a ha => hf.1 a (by simpa using ha))
    (long_level_units hp.not_isUnit hk hc 0).2
    (det_digit_congr (A := A) (B := B) hc S (E S))
  rw [normalized_as_similitude hπ hu,normalized_as_similitude hπ hu,← he,
    ← conjugate_right e hp hu hf h (hE S),← similitude_mul,Matrix.mul_assoc x,
    ← Matrix.map_mul,Matrix.mul_assoc x,← Matrix.map_mul,← Matrix.mul_assoc (digitUpper O (E S)),
    digit_cancel,Matrix.one_mul]

include e hπ hp hm hf in
theorem induced_section : RamifiedSection π 1 χ (induced p f) := by
  refine ⟨hf.1,?_,?_⟩
  · intro P Q D hP x
    have hu := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
    let u := Units.mk0 _ hu
    have h := similitude_mem u⁻¹ hP
    rw [similitude_blocks,smul_zero] at h
    rw [induced_sum,induced_sum,← mul_div_assoc,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [normalized_as_similitude hπ hu,normalized_as_similitude hπ hu,Matrix.mul_assoc,
      similitude_mul,similitude_blocks,smul_zero,hf.2.1 _ _ _ h]
  · intro A B C D hk hc x
    exact induced_right e hπ hp hm hf hk (fun i j => by simpa using hc i j) x

end RamifiedSiegelSeries.GlobalHecke
