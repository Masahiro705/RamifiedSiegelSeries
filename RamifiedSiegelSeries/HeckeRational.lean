module

public import RamifiedSiegelSeries.HeckeIteration
public import RamifiedSiegelSeries.HeckeScale
public import RamifiedSiegelSeries.MatrixLimit

/-!
# Rationality of the standard intertwining integral

The entries of the finite transfer matrix are Laurent polynomials.
Each observed coordinate of its powers converges on the right half-plane.
Cayley–Hamilton then supplies polynomial certificates, including a
nonzero denominator independent of the Fourier coefficient.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open MeasureTheory Filter Matrix Polynomial
open scoped Topology Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {n : ℕ}
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Finite (Level π 1)] [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] {ω : F → ℂ}
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hω : TameQuadratic π ω)
    (hsq : ∀ x, x ≠ 0 → ω x ^ 2 = 1)

include hl hv hp ht hω hsq

/-- A finite formula for every entry of the intertwiner. Here B is the
polynomial transfer matrix obtained by clearing d. The exponent r
need not be maximal for this identity. Maximality is used below to
guarantee a nonzero denominator. -/
theorem intertwiningMatrix_formula [∀ r, Fintype (Level π r)] [Fintype (State π n)]
    (A : ℂ → Matrix (State π n) (State π n) ℂ)
    (he : ∀ (s : ℂ) (f : Block n F → ℂ), PrincipalSection π (centered π ω n s) f →
      stateValues π (transfer π (centered π ω n s) f) = A s *ᵥ stateValues π f)
    (B : Matrix (State π n) (State π n) ℂ[X]) (d : ℂ[X])
    (hd : ∀ s : ℂ, d.eval (spectralVar π s) ≠ 0)
    (hB : ∀ s : ℂ, d.eval (spectralVar π s) • A s = B.map (eval (spectralVar π s)))
    (Q : Polynomial ℂ[X]) (r : ℕ) (hQ : B.charpoly = (X - C d)^r * Q)
    (i j : Fin (n+1)) (s : ℂ) (hs : (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2) :
    (Q.eval d * C ((Nat.card (Level π 1) : ℂ) ^ (n*(n+1)/2))).eval (spectralVar π s) *
        intertwiningMatrix π μ ω s i j =
      ((aeval B Q *ᵥ (fun k => C (stateValues π (translated π ω 0 i j) k)))
        (longState π n)).eval (spectralVar π s) := by
  let _ := sigmaFinite_of_lattice (IsFractionRing.injective O F) hp.ne_zero hl hv
    (denominator_of_dvr F hp)
  let S := {s : ℂ | (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2}
  let b := stateValues π (translated π ω 0 i j)
  let c := (Nat.card (Level π 1) : ℂ) ^ (n*(n+1)/2)
  let v := fun s => c * intertwiningMatrix π μ ω s i j
  have H (s : ℂ) (hs : s ∈ S) :
      Tendsto (fun k : ℕ => ((A s)^k *ᵥ b) (longState π n)) atTop (𝓝 (v s)) := by
    have hf := translated_principal hp hω s i j
    have hc := hω.inducing_tame hp (inverseNorm_spec F hp) n s
    have hi := intertwiningMatrix_integrable hl hv hp hω hsq (s := s) hs i j
    have H := hf.1.tendsto_cells hp hl hv hi
    refine H.congr' (Eventually.of_forall fun k => ?_)
    rw [← hf.iterate_cells hp hc, transfer_powers hp (he s) hf, translated_state hp ht hω]
  rw [eval_mul,eval_C,mul_assoc]
  exact matrix_limit_formula (S := S) (spectralVar π) A B d Q r hQ b
    (longState π n) v (fun s _ => hd s) (fun s _ => hB s) H s hs

theorem intertwiningMatrix_rational :
    ∃ (D : ℂ[X]) (P : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X]), D ≠ 0 ∧
      ∀ s : ℂ, (n : ℝ)*(n+1)/2 < s.re + ((n : ℝ)+1)/2 → ∀ i j,
        D.eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) * intertwiningMatrix π μ ω s i j =
          (P i j).eval ((Nat.card (Level π 1) : ℂ) ^ (-s)) := by
  let _ : ∀ r, Fintype (Level π r) := fun r => @Fintype.ofFinite _ (level_finite hp.ne_zero r)
  let _ : Fintype (State π n) := Fintype.ofFinite _
  obtain ⟨A,ha,he⟩ := transfer_matrix (n := n) hp ht ω
  obtain ⟨d,B,hd,hB⟩ := common_matrix (A := A) ha
  obtain ⟨Q,hQ,hD⟩ := B.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    B.charpoly_monic.ne_zero d
  have hc : (Nat.card (Level π 1) : ℂ) ^ (n*(n+1)/2) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine ⟨Q.eval d * C ((Nat.card (Level π 1) : ℂ) ^ (n*(n+1)/2)),
    Matrix.of fun i j => (aeval B Q *ᵥ (fun k =>
      C (stateValues π (translated π ω 0 i j) k))) (longState π n),
    mul_ne_zero (fun h => hD (dvd_iff_isRoot.mpr h)) (C_ne_zero.mpr hc),?_⟩
  intro s hs i j
  exact intertwiningMatrix_formula hl hv hp ht hω hsq A he B d
    (fun s => hd s trivial) (fun s => hB s trivial) Q _ hQ i j s hs

end RamifiedSiegelSeries.Local
