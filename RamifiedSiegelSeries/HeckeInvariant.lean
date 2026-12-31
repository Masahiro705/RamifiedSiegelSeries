module

public import RamifiedSiegelSeries.HeckeCoset
public import RamifiedSiegelSeries.DeterminantBound

/-!
# The two-digit Hecke operator preserves principal invariance

When the upper-right block is divisible by π³, conjugating by the
diagonal element divides that block by π² and still gives an integral
principal matrix. The coset permutation then reindexes the finite sum.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {A B C D : Matrix (Fin n) (Fin n) O} {k : Block n O}

theorem hecke_upper_map (F : Type*) [Field F] [Algebra O F] (π : O)
    (X : Sym n (Level π 2)) :
    (heckeUpper π X).map (algebraMap O F) = unipotent (integralSym F (heckeDigit π X)) := by
  simp [heckeUpper, unipotent, integralSym, fromBlocks_map]

theorem heckeFactor_upper (h : (residue π 3).mapMatrix B = 0) :
    ∃ E : Matrix (Fin n) (Fin n) O, B = π^2 • E ∧ (residue π 1).mapMatrix E = 0 := by
  have hd (i j : Fin n) : π^3 ∣ B i j :=
    (residue_zero_iff _ _ _).mp (congrArg (fun M => M i j) h)
  choose W hW using hd
  refine ⟨π • Matrix.of W, ?_, ?_⟩
  · rw [smul_smul, ← pow_succ]
    exact Matrix.ext hW
  · refine Matrix.ext fun i j => (residue_zero_iff _ _ _).mpr ?_
    rw [pow_one]
    exact dvd_mul_right _ _

variable [IsDomain O]

theorem heckeConj_sp (hp : Irreducible π)
    (h : fromBlocks A (π^2 • B) C D ∈ symplecticGroup (Fin n) O) :
    fromBlocks A B (π^2 • C) D ∈ symplecticGroup (Fin n) O := by
  simp only [SymplecticGroup.fromBlocks_mem_iff, transpose_smul, Matrix.mul_smul,
    Matrix.smul_mul] at h ⊢
  exact ⟨congrArg (π^2 • ·) h.1,
    (smul_right_inj (pow_ne_zero 2 hp.ne_zero)).mp h.2.1, h.2.2⟩

variable [IsFractionRing O F]

omit [IsDomain O] in
theorem heckeConj_diag (hp : Irreducible π) :
    (fromBlocks A (π^2 • B) C D).map (algebraMap O F) * heckeDiag F π n =
      heckeDiag F π n * (fromBlocks A B (π^2 • C) D).map (algebraMap O F) := by
  have hp' := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  have he : (algebraMap O F π)⁻¹ * algebraMap O F π ^ 2 = algebraMap O F π := by
    rw [sq, inv_mul_cancel_left₀ hp']
  simp only [heckeDiag, fromBlocks_map, fromBlocks_multiply, map_smul_algebra, map_pow,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, smul_zero, add_zero, zero_add, smul_smul, he, mul_comm _ (algebraMap O F π)⁻¹]

theorem heckeConj_exists (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hp : Irreducible π) (hk : k ∈ symplecticGroup (Fin n) O)
    (h1 : (residue π 1).mapMatrix k = 1)
    (h3 : (residue π 3).mapMatrix k.toBlocks₁₂ = 0) :
    ∃ h : Block n O, h ∈ symplecticGroup (Fin n) O ∧ (residue π 1).mapMatrix h = 1 ∧
      k.map (algebraMap O F) * heckeDiag F π n = heckeDiag F π n * h.map (algebraMap O F) := by
  obtain ⟨E,he,hE⟩ := heckeFactor_upper h3
  rw [← fromBlocks_toBlocks k, he] at hk h1 ⊢
  obtain ⟨ha,_,_,hd⟩ := principal_blocks.mp h1
  refine ⟨_,heckeConj_sp hp hk, principal_blocks.mpr ⟨ha,hE,?_,hd⟩, heckeConj_diag hp⟩
  refine Matrix.ext fun i j => (residue_zero_iff _ _ _).mpr ?_
  rw [pow_one]
  exact (dvd_pow_self π (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)

variable [IsLocalRing O] [Fintype (Level π 2)] [DecidableEq (Level π 2)]

omit [IsFractionRing O F] [DecidableEq (Level π 2)] in
theorem hecke_permutation (hp : Irreducible π) (hk : k ∈ symplecticGroup (Fin n) O)
    (h1 : (residue π 1).mapMatrix k = 1) :
    ∃ e : Equiv.Perm (Sym n (Level π 2)), ∀ X,
      (residue π 3).mapMatrix (heckeUpperNeg π (e X) * (k * heckeUpper π X)).toBlocks₁₂ = 0 := by
  have h (X : Sym n (Level π 2)) := heckeCoset_exists hp
    (mul_mem hk (heckeUpper_sp π X)) (by rw [map_mul, h1, heckeUpper_principal, Matrix.one_mul])
  choose e he using h
  have hi : Function.Injective e := by
    intro X Z hXZ
    have hx := he X
    have hz := he Z
    rw [hXZ, ← Matrix.mul_assoc] at hx
    rw [← Matrix.mul_assoc] at hz
    exact heckeCoset_injective hp
      (by rw [map_mul, heckeUpperNeg_principal, h1, Matrix.one_mul]) hx hz
  exact ⟨Equiv.ofBijective e (⟨hi, Finite.surjective_of_injective hi⟩), he⟩

/-- The principal right level is preserved under every iteration of this operator. -/
theorem K1Invariant.hecke_map {f : Block n F → ℂ} (hf : K1Invariant π f) (hp : Irreducible π) :
    K1Invariant π (hecke π f) := by
  intro k hk h1 g
  obtain ⟨e,he⟩ := hecke_permutation hp hk h1
  unfold hecke
  refine Fintype.sum_equiv e _ _ fun X => ?_
  have hk' := mul_mem (heckeUpperNeg_sp π (e X)) (mul_mem hk (heckeUpper_sp π X))
  obtain ⟨h,hh,h0,hg⟩ := heckeConj_exists F hp hk' (by
    rw [map_mul, map_mul, heckeUpperNeg_principal, heckeUpper_principal, h1, Matrix.one_mul,
      Matrix.one_mul]) (he X)
  rw [← hecke_upper_map, ← hecke_upper_map, ← hf h hh h0
    (g * (heckeUpper π (e X)).map (algebraMap O F) * heckeDiag F π n),
    Matrix.mul_assoc _ (heckeDiag F π n), ← hg, ← Matrix.mul_assoc, Matrix.mul_assoc g,
    ← Matrix.map_mul, Matrix.mul_assoc g ((heckeUpper π (e X)).map _), ← Matrix.map_mul,
    ← Matrix.mul_assoc (heckeUpper π (e X)), heckeUpper_cancel, Matrix.one_mul]

end RamifiedSiegelSeries.Local
