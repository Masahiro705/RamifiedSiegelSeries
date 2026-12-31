module

public import RamifiedSiegelSeries.MarkedBlock
public import RamifiedSiegelSeries.MarkedHigher
public import RamifiedSiegelSeries.MarkedSeries

/-!
# Vanishing at the sharp degree bound for the ramified Siegel series

For a sorted diagonal input write [b,b+d) for the entire run of the
exponent at the cut t. The proof starts at this run, then appends every
larger exponent. It uses the local period sum throughout. No identification
of the entire partition formula with the local integral is assumed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset Insertion Polynomial MeasureTheory
open scoped Classical

variable {n b d : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] {t : Fin (n+1)}

/-- Theorem 2.16 including both exceptional cases, for the integral in
the full exponent σ. Only the initial n terms of a and u are used. -/
theorem uncenteredSeries_coeff_zero_iff [Finite (Level π 1)]
    [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F n)) (hv : μ (haarLattice O F n) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (a : ℕ → ℕ) (u : ℕ → O)
    (hα : ∀ i < n, IsUnit (u i))
    (ha : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    (hb : b ≤ t.val) (hcut : t.val < b+d) (hn : b+d ≤ n)
    (hblock : ∀ i < n, a i = a t.val ↔ b ≤ i ∧ i < b+d) :
    ∃ P : ℂ[X], P.natDegree ≤ top (fun i : Fin n => a i.val) t.val ∧
      (P.coeff (top (fun i : Fin n => a i.val) t.val) = 0 ↔
        Cancellation.criterion (fun l => ω (algebraMap O F (-u (b+l))))
          (Peak.count a (a t.val) b) d (b+d-t.val)) ∧
      ∀ σ : ℂ, uncenteredSeries π μ ψ
        (diagonal (diagonalData π (fun i => a i.val) (fun i => u i.val))) ω σ t =
          P.eval ((Nat.card (Level π 1) : ℂ) ^ (-σ)) := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  have hz : (Real.sqrt (Nat.card (Level π 1)) : ℂ)^2 = (Nat.card (Level π 1) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  have hleft (i) (hi : i < b) : a i < a t.val :=
    lt_of_le_of_ne (ha _ _ (by omega) (by omega))
      (fun h => hi.not_ge ((hblock i (by omega)).mp h).1)
  have hright (i) (hi : b+d ≤ i) (hi' : i < n) : a t.val < a i :=
    lt_of_le_of_ne (ha _ _ (by omega) hi')
      (fun h => hi.not_gt ((hblock i hi').mp h.symm).2)
  have he (i) (hi : b ≤ i) (hi' : i < b+d) :=
    (hblock i (hi'.trans_le hn)).mpr ⟨hi,hi'⟩
  have hbase := Sharp.marked_block (t := ⟨t.val,by omega⟩) hp ht hψ hω hz a u
    (fun i hi => hα i (hi.trans_le hn)) hb hcut hleft he
  have hm (i) (hi : i < b+d) : a i ≤ a t.val := by
    rcases lt_or_ge i b with h|h
    · exact (hleft i h).le
    exact (he i h hi).le
  obtain ⟨x,hx,hz'⟩ := Sharp.marked_higher (t := t) hp ht hψ hω hz a u hα ha
    hn hcut.le hm hright _ hbase
  obtain ⟨P,hP,hiff,hval⟩ := Sharp.marked_series hl hv hp ht hψ hω
    (fun i => hα _ i.isLt) (fun i =>
      (single_le_sum (f := fun j : Fin n => a j.val)
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_left _ _)) hx
  exact ⟨P,hP,hiff.trans hz',hval⟩

end RamifiedSiegelSeries.Local
