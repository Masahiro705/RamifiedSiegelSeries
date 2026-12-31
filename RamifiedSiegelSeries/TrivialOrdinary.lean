module

public import RamifiedSiegelSeries.TrivialRecursion
public import RamifiedSiegelSeries.TrivialDensity
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Regularized descent and the ordinary Siegel series

The rank-polynomial identity extends to every complex exponent. At Y = 1
the last term of the tridiagonal operator vanishes and one obtains a
recursion for ordinary Siegel polynomials evaluated at q^(-σ).
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset MeasureTheory Filter
open scoped Topology Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {ω : F → ℂ} [Finite (Level π 1)]
    {m e : ℕ} {A : Fin m → ℕ} {α : Fin m → O} {a : O} {z : ℂ}


variable [MeasurableSpace F] [MeasurableAdd F]

theorem continuous_component {μ : Measure (Sym2 (Fin m) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F m)) (hv : μ (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    {T : Matrix (Fin m) (Fin m) O} (hb : PolarBound π e T) (j : Fin (m+1)) :
    Continuous (fun σ => uncenteredSeries π μ ψ T 1 σ j) := by
  obtain ⟨P,_,_,h⟩ := siegelSeries_polynomial hl hv hp ht hψ hb j
  simp only [uncenteredSeries,h]
  apply P.continuous.comp
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ContinuousAt.const_cpow _ (.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  exact (continuousAt_id.sub continuousAt_const).neg

theorem continuous_rankSum {μ : Measure (Sym2 (Fin m) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F m)) (hv : μ (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    {T : Matrix (Fin m) (Fin m) O} (hb : PolarBound π e T) (Y : ℂ) :
    Continuous (fun σ => rankSum (uncenteredSeries π μ ψ T 1 σ) Y) :=
  continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_component hl hv hp ht hψ hb j)

variable {μ : Measure (Sym2 (Fin (m+1)) → F)} [μ.IsAddLeftInvariant]
    {ν : Measure (Sym2 (Fin m) → F)} [ν.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hsq : ∀ x, x ≠ 0 → ω x^2=1)
    (hπ : ω (algebraMap O F π) = 1) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hA : ∀ i, A i ≤ e)

include hl hv hl' hv' hp ht hψ hω hsq hπ hz hα ha hA


theorem rank_descent_all (s Y : ℂ) :
    let p := seriesParams hψ ω z s
    let S := uncenteredSeries π μ ψ (raiseForm π A α a e) 1
    let L := uncenteredSeries π ν ψ (diagonal (diagonalData π A α)) 1
    (1-scale p (m+1))*rankSum (S s) Y + gunjiStep hψ ω z A α a e s * Y * rankSum (L s) Y =
      descent p m (rankSum (L (s-1))) Y := by
  let p := seriesParams hψ ω z
  let S := fun d => uncenteredSeries π μ ψ (raiseForm π A α a d) 1
  let L := uncenteredSeries π ν ψ (diagonal (diagonalData π A α)) 1
  let H := gunjiStep hψ ω z A α a e
  have hb {d : ℕ} (hd : e ≤ d) : PolarBound π d (raiseForm π A α a d) := by
    apply PolarBound.diag_of_dvd ht
    intro i
    cases i using Fin.cases with
    | zero => exact ha.dvd_mul_right.mp dvd_rfl
    | succ i => simpa using (diag_bound π hα hA i).trans (pow_dvd_pow π hd)
  have hld := PolarBound.diag_of_dvd ht (diag_bound π hα hA)
  have hL (W : ℂ) : Continuous fun σ => rankSum (L σ) W :=
    continuous_rankSum hl' hv' hp ht hψ hld W
  have hS : Continuous fun σ => rankSum (S e σ) Y :=
    continuous_rankSum hl hv hp ht hψ (hb le_rfl) Y
  have hH : Continuous H := by
    let j := (Fin.last m).castSucc
    have he : H = fun σ => S (e+2) σ j - S e σ j := by
      funext σ
      have h := siegel_two_step hp ht hψ hω hz hα ha hsq hπ hl hv hl' hv' hA σ (Fin.last m)
      simp only [uncenteredSeries,siegelSeries_last hl' hv' hp hψ,mul_one] at h
      exact h.symm
    rw [he]
    exact (continuous_component hl hv hp ht hψ (hb (Nat.le_add_right e 2)) j).sub
      (continuous_component hl hv hp ht hψ (hb le_rfl) j)
  have hT : Continuous fun σ => (p σ).T :=
    continuous_iff_continuousAt.mpr fun _ =>
      continuousAt_id.neg.const_cpow (.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  have hW (k : ℕ) : Continuous fun σ => scale (p σ) k := by
    change Continuous fun σ => (p s).q^(k+1)*(p σ).T^2
    exact continuous_const.mul (hT.pow 2)
  let f := fun σ => (1-scale (p σ) (m+1))*rankSum (S e σ) Y + H σ*Y*rankSum (L σ) Y
  let g := fun σ => descent (p σ) m (rankSum (L (σ-1))) Y
  have hf : Continuous f := ((continuous_const.sub (hW _)).mul hS).add
    ((hH.mul continuous_const).mul (hL Y))
  have hg : Continuous g := by
    have hs (W : ℂ) : Continuous fun σ => rankSum (L (σ-1)) W :=
      (hL W).comp (continuous_id.sub continuous_const)
    change Continuous fun σ => (1-(p σ).T*Y)*(1+(p s).q*(p σ).T*Y)*rankSum (L (σ-1)) Y +
      scale (p σ) m * (Y-1)*(Y+(p s).q)*rankSum (L (σ-1)) (Y/(p s).q)
    exact (((continuous_const.sub (hT.mul continuous_const)).mul
      (continuous_const.add ((continuous_const.mul hT).mul continuous_const))).mul (hs Y)).add
        ((((hW m).mul continuous_const).mul continuous_const).mul (hs (Y/(p s).q)))
  have he : f =ᶠ[𝓝[≠] s] g := by
    filter_upwards [regular_eventually hp hz hψ ω (m+1) s] with t ht'
    exact rank_descent hl hv hl' hv' hp ht hψ hω hsq hπ hz hα ha hA t ht'.1 Y
  exact tendsto_nhds_unique ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

theorem ordinary_descent (s : ℂ) :
    let p := seriesParams hψ ω z s
    let S := uncenteredSeries π μ ψ (raiseForm π A α a e) 1
    let L := uncenteredSeries π ν ψ (diagonal (diagonalData π A α)) 1
    (1-scale p (m+1))*(∑ i, S s i) + gunjiStep hψ ω z A α a e s*(∑ i, L s i) =
      (1-p.T)*(1+p.q*p.T)*(∑ i, L (s-1) i) := by
  simpa only [rankSum,one_pow,one_mul,mul_one,descent,sub_self,mul_zero,zero_mul,add_zero]
    using rank_descent_all hl hv hl' hv' hp ht hψ hω hsq hπ hz hα ha hA s 1

/-- The unweighted specialization in finite Fourier normalization. Both
polynomials may be taken at the same arbitrary level above e. -/
theorem ordinary_polynomial [∀ k, Fintype (Level π k)] {r : ℕ} (hr : e < r) (s : ℂ) :
    let q := Nat.card (Level π 1)
    let p := seriesParams hψ ω z s
    let S := siegelPolynomial q (hψ.level r) (reduceMatrix π r (raiseForm π A α a e))
    let L := siegelPolynomial q (hψ.level r)
      (reduceMatrix π r (diagonal (diagonalData π A α)))
    (1-scale p (m+1))*S.eval p.T + gunjiStep hψ ω z A α a e s*L.eval p.T =
      (1-p.T)*(1+p.q*p.T)*L.eval (p.q*p.T) := by
  have hld := PolarBound.diag_of_dvd ht (diag_bound π hα hA)
  have hb : PolarBound π e (raiseForm π A α a e) := by
    apply PolarBound.diag_of_dvd ht
    intro i
    cases i using Fin.cases with
    | zero => exact ha.dvd_mul_right.mp dvd_rfl
    | succ i => simpa using diag_bound π hα hA i
  have h := ordinary_descent hl hv hl' hv' hp ht hψ hω hsq hπ hz hα ha hA s
  dsimp only at h
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [sum_uncentered hp ht hψ hl hv hb hr,sum_uncentered hp ht hψ hl' hv' hld hr,
    sum_uncentered hp ht hψ hl' hv' hld hr,show -(s-1) = 1 + -s by ring,
    Complex.cpow_add _ _ hq,Complex.cpow_one] at h
  simp only [seriesParams,Insertion.Params.q,hz] at h ⊢
  exact h

end RamifiedSiegelSeries.Local.Trivial
