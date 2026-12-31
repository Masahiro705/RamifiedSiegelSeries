module

public import RamifiedSiegelSeries.TrivialTwist
public import RamifiedSiegelSeries.HeckeRational

/-!
# Rational continuation of the trivial-character intertwining matrix

A Hecke step uses only multiplicativity and the value at one. The
initial state is independent of the twist by quadratic cancellation.
Cayley–Hamilton on the same finite state space then gives the matrix.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix MeasureTheory Filter Polynomial
open scoped Classical Topology

section

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n r : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {χ : F → ℂ} {f : Block n F → ℂ}

variable [∀ k, Fintype (Level π k)]

omit [IsDiscreteValuationRing O] in
theorem transfer_cell (hf : PrincipalSection π χ f) (hp : Irreducible π)
    (hχ : UnitParameter O χ) (h1 : χ 1 = 1) (A : Sym n (Level π r)) :
    cellValue π (transfer π χ f) r A =
      ∑ B : Sym n (Level π 2), cellValue π f (r+2) (digitEquiv hp n r (A,B)) := by
  have h := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  unfold cellValue transfer hecke
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hd : fromBlocks ((algebraMap O F π)⁻¹ • 1) 0 0 (algebraMap O F π • 1) ∈
      symplecticGroup (Fin n) F := by simpa using (diag_mem (n := n) (inv_ne_zero h))
  rw [hecke_cell hp, hf.2 _ _ _ hd, det_smul, det_one, Fintype.card_fin, mul_one, ← mul_assoc,
    ← hχ.1, inv_mul_cancel₀ (pow_ne_zero _ h), h1, one_mul]
  exact (hf.1.cell_reduce hp (r+2) (combineDigits π r A B)).symm

theorem iterate_cells (hf : PrincipalSection π χ f) (hp : Irreducible π)
    (hχ : UnitParameter O χ) (h1 : χ 1 = 1) (k : ℕ) :
    stateValues π ((transfer π χ)^[k] f) (longState π n) =
      ∑ A : Sym n (Level π (k*2)), cellValue π f (k*2) A := by
  induction k generalizing f with
  | zero => exact hf.initial hp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (hf.step hp), Nat.succ_mul,
      ← Equiv.sum_comp (digitEquiv hp n (k*2)), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun A _ => transfer_cell hf hp hχ h1 A

end

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O))


theorem one (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (hp : Irreducible π) (n : ℕ) (s : ℂ) :
    centered π (1 : F → ℂ) n s 1 = 1 := by
  simpa using (unit (F := F) hp n s isUnit_one)

omit [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F] in
theorem translated_state (hp : Irreducible π) (ht : IsUnit (2:O))
    (s : ℂ) (i j : Fin (n+1)) :
    stateValues π (translated π (1 : F → ℂ) s i j) = stateValues π (translated π (1 : F → ℂ) 0 i j) := by
  funext k
  unfold stateValues translated
  rw [← Matrix.map_mul]
  obtain ⟨ω,hω,hsq,_⟩ := exists_tameQuadratic F hp ht
  simp only [standard_factor hp hω hsq]
  congr 1
  exact sectionAt_integral hp ht hω s j (mul_mem (liftState k).property (weyl_symplectic O i))

include hl hv hp ht

/-- A finite formula for every entry of the intertwiner. Here B is the
polynomial transfer matrix obtained by clearing d. The exponent r
need not be maximal for this identity. Maximality is used below to
guarantee a nonzero denominator. -/
theorem intertwiningMatrix_formula [∀ r, Fintype (Level π r)] [Fintype (State π n)]
    (A : ℂ → Matrix (State π n) (State π n) ℂ)
    (he : ∀ (s : ℂ) (f : Block n F → ℂ), PrincipalSection π (centered π 1 n s) f →
      stateValues π (transfer π (centered π 1 n s) f) = A s *ᵥ stateValues π f)
    (B : Matrix (State π n) (State π n) ℂ[X]) (d : ℂ[X])
    (hd : ∀ s : ℂ, d.eval (spectralVar π s) ≠ 0)
    (hB : ∀ s : ℂ, d.eval (spectralVar π s) • A s = B.map (eval (spectralVar π s)))
    (Q : Polynomial ℂ[X]) (r : ℕ) (hQ : B.charpoly = (X - C d)^r * Q)
    (i j : Fin (n+1)) (s : ℂ) (hs : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
    (Q.eval d * C ((Nat.card (Level π 1) : ℂ) ^ (n*(n+1)/2))).eval (spectralVar π s) *
        intertwiningMatrix π μ 1 s i j =
      ((aeval B Q *ᵥ (fun k => C (stateValues π (translated π (1 : F → ℂ) 0 i j) k)))
        (longState π n)).eval (spectralVar π s) := by
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  let S := {s : ℂ | (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2}
  let b := stateValues π (translated π (1 : F → ℂ) 0 i j)
  let c := (Nat.card (Level π 1) : ℂ) ^ (n*(n+1)/2)
  let v := fun s => c * intertwiningMatrix π μ 1 s i j
  have H (s : ℂ) (hs : s ∈ S) :
      Tendsto (fun k : ℕ => ((A s)^k *ᵥ b) (longState π n)) atTop (𝓝 (v s)) := by
    have hf : PrincipalSection π (centered π (1 : F → ℂ) n s) (translated π 1 s i j) :=
      PrincipalSection.translate (standard F hp s j).1 (weyl_symplectic O i)
    have hc := unitParameter F hp n s
    have hi := intertwiningMatrix_integrable hl hv hp (s := s) hs i j
    have H := hf.1.tendsto_cells hp hl hv hi
    refine H.congr' (Eventually.of_forall fun k => ?_)
    rw [← iterate_cells hf hp hc (one F hp n s), transfer_powers hp (he s) hf, translated_state hp ht]
  rw [eval_mul,eval_C,mul_assoc]
  exact matrix_limit_formula (S := S) (spectralVar π) A B d Q r hQ b
    (longState π n) v (fun s _ => hd s) (fun s _ => hB s) H s hs

theorem intertwiningMatrix_rational :
    ∃ (D : ℂ[X]) (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]), D ≠ 0 ∧
      ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
        D.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) * intertwiningMatrix π μ 1 s i j =
          (P i j).eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) := by
  let _ : ∀ r, Fintype (Level π r) := fun r => @Fintype.ofFinite _ (level_finite hp.ne_zero r)
  let _ : Fintype (State π n) := Fintype.ofFinite _
  obtain ⟨A,ha,he⟩ := transfer_matrix (n := n) hp ht (1 : F → ℂ)
  obtain ⟨d,B,hd,hB⟩ := common_matrix (A := A) ha
  obtain ⟨Q,hQ,hD⟩ := B.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    B.charpoly_monic.ne_zero d
  have hc : (Nat.card (Level π 1) : ℂ) ^ (n*(n+1)/2) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine ⟨Q.eval d * C ((Nat.card (Level π 1) : ℂ) ^ (n*(n+1)/2)),
    Matrix.of fun i j => (aeval B Q *ᵥ (fun k =>
      C (stateValues π (translated π (1 : F → ℂ) 0 i j) k))) (longState π n),
    mul_ne_zero (fun h => hD (dvd_iff_isRoot.mpr h)) (C_ne_zero.mpr hc),?_⟩
  intro s hs i j
  exact intertwiningMatrix_formula hl hv hp ht A he B d
    (fun s => hd s trivial) (fun s => hB s trivial) Q _ hQ i j s hs

end RamifiedSiegelSeries.Local.Trivial
