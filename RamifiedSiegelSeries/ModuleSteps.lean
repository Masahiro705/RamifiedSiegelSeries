module

public import RamifiedSiegelSeries.ModuleRows
public import RamifiedSiegelSeries.ModuleFactor

/-!
# From differences of Jacquet integrals to polynomial row operations

The same scalar polynomial acts on every cusp. The last slot of a
difference vanishes, so the lower rank row needs only zero padding.
-/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule.Datum
open Polynomial Matrix MeasureTheory Finset
open scoped Classical
variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsDomain O]
  [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} [Finite (Level π 1)]
  [MeasurableSpace F] [MeasurableAdd₂ F] (D : Datum π F)
  {m : ℕ} {A : Fin m → ℕ} {α : Fin m → O} {a b : O} {e : ℕ} {z : ℂ}

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem cons_unit (ha : IsUnit a) (hα : ∀ i, IsUnit (α i)) :
    ∀ i : Fin (m+1), IsUnit ((Fin.cons a α : Fin (m+1) → O) i) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa
  | succ j => simpa using hα j

theorem row_cons_eval (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a)
    (A : Fin m → ℕ) (e : ℕ) (t : Fin (m+1)) (σ : ℂ) :
    (D.row (Fin.cons e A) (Fin.cons a α) (cons_unit ha hα) t.val).eval ((q π)^(-σ)) =
    uncenteredSeries π (D.μ (m+1)) D.ψ (raiseForm π A α a e) D.ω σ t.castSucc := by
  have he : diagonalData π (Fin.cons e A) (Fin.cons a α) =
      Fin.cons (π^e*a) (diagonalData π A α) := by
    funext i
    cases i using Fin.cases <;> simp [diagonalData]
  exact (D.row_eval (Fin.cons e A) (Fin.cons a α) (cons_unit ha hα) t.castSucc σ).trans
    (by rw [he]; rfl)

private theorem difference_row {p : ℂ[X]} {w u v : Row}
    (sw : Supported m w) (su : Supported (m+1) u) (sv : Supported (m+1) v)
    (lu : u (m+1) = 1) (lv : v (m+1) = 1)
    (h : ∀ (t : Fin (m+1)) (σ : ℂ), (u t.val).eval ((q π)^(-σ)) -
      (v t.val).eval ((q π)^(-σ)) = p.eval ((q π)^(-σ)) * (w t.val).eval ((q π)^(-σ)))
    (hp : Irreducible π) : p • w = u - v := by
  funext i
  by_cases hi : i < m+1
  · apply polynomial_ext hp
    intro σ
    simp only [Pi.smul_apply, smul_eq_mul, eval_mul, Pi.sub_apply, eval_sub]
    exact (h ⟨i,hi⟩ σ).symm
  · by_cases he : i = m+1
    · subst i
      simp [lu,lv,sw _ (Nat.lt_succ_self _)]
    · simp [su i (by omega), sv i (by omega), sw i (by omega)]

theorem step_row (hz : z^2 = q π) (hα : ∀ i, IsUnit (α i))
    (ha : IsUnit a) (hA : ∀ i, A i ≤ e+1) :
    moduleStep (seriesParams D.hψ D.ω z 0) A (signs D.ω α) (D.ω (algebraMap O F (-a))) e •
      D.row A α hα =
    D.row (Fin.cons (e+1) A) (Fin.cons a α) (cons_unit ha hα) -
    D.row (Fin.cons e A) (Fin.cons a α) (cons_unit ha hα) := by
  refine difference_row (D.row_supported _ _ _) (D.row_supported _ _ _) (D.row_supported _ _ _)
    (D.row_last _ _ _) (D.row_last _ _ _) ?_ D.hp
  intro t σ
  rw [D.row_cons_eval hα ha, D.row_cons_eval hα ha, D.row_eval, moduleStep_eval]
  exact siegel_one_step D.hp D.ht D.hψ D.hω hz hα ha (D.hl _) (D.hv _) (D.hl _) (D.hv _) hA σ t

theorem sign_row (hz : z^2 = q π) (hα : ∀ i, IsUnit (α i))
    (ha : IsUnit a) (hb : IsUnit b) (hA : ∀ i, A i ≤ e) :
    moduleSign (seriesParams D.hψ D.ω z 0) A (signs D.ω α)
      (D.ω (algebraMap O F (-a))) (D.ω (algebraMap O F (-b))) e • D.row A α hα =
    D.row (Fin.cons e A) (Fin.cons a α) (cons_unit ha hα) -
    D.row (Fin.cons e A) (Fin.cons b α) (cons_unit hb hα) := by
  refine difference_row (D.row_supported _ _ _) (D.row_supported _ _ _) (D.row_supported _ _ _)
    (D.row_last _ _ _) (D.row_last _ _ _) ?_ D.hp
  intro t σ
  rw [D.row_cons_eval hα ha, D.row_cons_eval hα hb, D.row_eval]
  exact siegel_sign_step (D.hl _) (D.hv _) (D.hl _) (D.hv _) D.hp D.ht D.hψ D.hω hz
    hα ha hb hA σ t

omit [IsDomain O] [IsDiscreteValuationRing O] [Finite (Level π 1)] [IsFractionRing O F] [MeasurableAdd₂ F] in
theorem unit_sign (v : ℂ) (hv : v^2 = 1) :
    ∃ a : O, IsUnit a ∧ D.ω (algebraMap O F (-a)) = v := by
  rcases eq_or_eq_neg_of_sq_eq_sq v 1 (by simpa using hv) with rfl | rfl
  · exact ⟨-1,isUnit_one.neg,by simp [D.hω.one]⟩
  · obtain ⟨t,ht,hne⟩ := D.hω.2.2.2
    refine ⟨-t,ht.neg,?_⟩
    rw [neg_neg]
    exact (eq_or_eq_neg_of_sq_eq_sq _ 1 (by simpa using D.hω.2.2.1 t ht)).resolve_left hne

omit [IsFractionRing O F] [MeasurableAdd₂ F] in
private theorem valid (hz : z^2 = q π) (hα : ∀ i, IsUnit (α i)) :
    let p := seriesParams D.hψ D.ω z 0
    p.z ≠ 0 ∧ p.g ≠ 0 ∧ p.pi^2 = 1 ∧ ∀ i, signs D.ω α i ≠ 0 := by
  have nz : z ≠ 0 := fun h => q_ne π (by rw [← hz,h]; simp)
  refine ⟨nz,div_ne_zero D.G_ne nz,?_,?_⟩
  · change (D.ω (algebraMap O F π))⁻¹ ^ 2 = 1
    rw [inv_pow,D.hπ,inv_one]
  · intro i
    have h : (signs D.ω α i)^2 = 1 := D.hω.2.2.1 _ (hα i).neg
    exact fun e => by simp [e] at h

theorem sign_sat (hz : z^2 = q π) (hα : ∀ i, IsUnit (α i))
    (h : m%2=1 ∨ (∑ i, A i)%2=0) : Sat (D.span (m+1)) (D.row A α hα) := by
  obtain ⟨hp,hg,hi,hu⟩ := D.valid hz hα
  refine moduleSign_mem (p := seriesParams D.hψ D.ω z 0) (A := A) hp hg hi hu ?_ h
  intro e hA
  obtain ⟨a,ha,ea⟩ := D.unit_sign 1 (by simp)
  obtain ⟨b,hb,eb⟩ := D.unit_sign (-1) (by simp)
  have hs := D.sign_row hz hα ha hb hA
  rw [ea,eb] at hs
  rw [hs]
  exact (D.span _).sub_mem (D.row_mem _ _ _) (D.row_mem _ _ _)

theorem wall_sat (hz : z^2 = q π) (hα : ∀ i, IsUnit (α i)) (hm : m%2=0) :
    Sat (D.span (m+1)) (wall (q π) m • D.row A α hα) := by
  by_cases hv : (∑ i, A i)%2 = 0
  · exact sat_smul _ (D.sign_sat hz hα (.inr hv))
  obtain ⟨hp,hg,hi,hu⟩ := D.valid hz hα
  let p := seriesParams D.hψ D.ω z 0
  have hs (e : ℕ) (hA : ∀ i, A i ≤ e+1) (v : ℂ) (hv : v^2 = 1) :
      moduleStep p A (signs D.ω α) v e • D.row A α hα ∈ D.span (m+1) := by
    obtain ⟨a,ha,ea⟩ := D.unit_sign v hv
    rw [← ea, D.step_row hz hα ha hA]
    exact (D.span _).sub_mem (D.row_mem _ _ _) (D.row_mem _ _ _)
  obtain ⟨k,hk⟩ := moduleStep_even_odd (p := p) hp hg hi hu hs hm (by omega)
  have hq : p.q = q π := hz
  rw [mul_smul,hq] at hk
  exact ⟨k,hk⟩

/-- Only exponents zero and one are needed to generate at the origin. -/
theorem small_atZero (hz : z^2 = q π) (hα : ∀ i, IsUnit (α i)) (hA : ∀ i, A i ≤ 1) :
    AtZero (D.small (m+1)) ((X : ℂ[X]) • D.row A α hα) := by
  obtain ⟨hp,hg,hi,hu⟩ := D.valid hz hα
  have hs : moduleStep (seriesParams D.hψ D.ω z 0) A (signs D.ω α) 1 0 • D.row A α hα ∈
      D.small (m+1) := by
    obtain ⟨a,ha,ea⟩ := D.unit_sign 1 (by simp)
    have h := D.step_row (e := 0) hz hα ha hA
    rw [ea] at h
    rw [h]
    apply (D.small _).sub_mem <;> apply D.small_mem <;> intro i <;>
      cases i using Fin.cases <;> simp [hA]
  obtain ⟨P,hP,h⟩ := moduleStep_zero (p := seriesParams D.hψ D.ω z 0) hp hg hi hu hs
  rw [mul_comm,mul_smul] at h
  exact ⟨P,hP,h⟩

end RamifiedSiegelSeries.Local.SiegelModule.Datum
