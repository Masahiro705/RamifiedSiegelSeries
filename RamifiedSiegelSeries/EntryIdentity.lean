module

public import RamifiedSiegelSeries.FrickeUnique
public import RamifiedSiegelSeries.FrickeRaw

/-! # Removing the Hecke denominator by Fricke uniqueness -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Polynomial MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F]
    [MeasurableMul₂ F] {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    {ω : F → ℂ} {β : ℂ}

theorem entryTest_of_adjacency
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)
    (hβ : β ^ 2 = ω (-1) / (Nat.card (Level π 1) : ℂ))
    (hc : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 →
      columnCommutes (Nat.card (Level π 1) : ℝ) (ω (-1)) (intertwiningMatrix π μ ω s))
    (D : ℂ[X]) (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X])
    (hM : ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
      D.eval (spectralVar π s) * intertwiningMatrix π μ ω s i j = (P i j).eval (spectralVar π s)) :
    entryTest (Nat.card (Level π 1) : ℝ) β D P := by
  let m := Nat.card (Level π 1)
  let q := (m:ℝ)
  have hm : 1 < m := residue_card_gt_one (π := π)
    (hp.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O)
  have hq : 1 < q := by change 1 < (m:ℝ); exact_mod_cast hm
  have hb : β^2 = ω (-1)/(q:ℂ) := by simpa [q,m] using hβ
  have he := hsq (-1) (neg_ne_zero.mpr one_ne_zero)
  have h0 : β ≠ 0 := by
    intro h
    have hw := hω.nonzero (neg_ne_zero.mpr one_ne_zero)
    exact div_ne_zero hw (Full.nz hq) (hb.symm.trans (by rw [h]; simp))
  let E := fun i j : Fin (n+1) => reversedCore q β n i j
  let R := Matrix.of fun i j => P i j * E 0 (Fin.last n) - D * E i j
  let c := fun j : Fin (n+1) =>
    ω (-1)^j.val * (q:ℂ)^(n*(n+1)/2) / (q:ℂ)^((n+1)*(n-j.val)/2)
  suffices H : ∀ i j, R i j = 0 from fun i j => sub_eq_zero.mp (H i j)
  apply fricke_unique hm hq (ω (-1)) R c
  intro s hs hr
  let z := spectralVar π s
  have hz : z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  have hu := inv_ne_zero (pow_ne_zero 2 hz)
  let M := intertwiningMatrix π μ ω s
  let B := rawMatrix q (z^2)⁻¹ β n
  let a := D.eval z * (E 0 (Fin.last n)).eval z
  have hR : evalMatrix R z = a • (M - B) := by
    ext i j
    change (P i j * E 0 (Fin.last n) - D * E i j).eval z = a * (M i j - B i j)
    have hE : (E i j).eval z = (E 0 (Fin.last n)).eval z * B i j :=
      (reversedCore_normalize hq hz hr β).2 i j
    have hP : D.eval z * M i j = (P i j).eval z := hM s hs i j
    rw [eval_sub, eval_mul,eval_mul, hE, ← hP]
    unfold a
    ring
  change columnCommutes q (ω (-1)) (evalMatrix R z) ∧ evalMatrix R z 0 (Fin.last n) = 0 ∧
    ∀ j, evalMatrix R z 0 j = c j * z^(n-j.val) * evalMatrix R z (Fin.last n) j.rev
  rw [hR]
  refine ⟨(hc s hs).sub_smul (fun j => rawMatrix_adjacency hq hu hr hb h0 _) a, ?_, ?_⟩
  · change a * (M 0 (Fin.last n) - B 0 (Fin.last n)) = 0
    rw [show M 0 (Fin.last n) = 1 from intertwiningMatrix_edge hl hv hp hω s,
      show B 0 (Fin.last n) = 1 from rawMatrix_edge hq hu hr β, sub_self, mul_zero]
  intro j
  have hA : M 0 j = c j * z^(n-j.val) * M (Fin.last n) j.rev := by
    unfold M c q m z
    rw [intertwiningMatrix_fricke hl hv hp ht hω hsq,Complex.ofReal_natCast]
    ring
  have hB : B 0 j = c j * z^(n-j.val) * B (Fin.last n) j.rev := by
    unfold B c
    rw [rawMatrix_fricke hq hz hr hb he]
    ring
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,hA,hB]
  ring

end RamifiedSiegelSeries.Local
