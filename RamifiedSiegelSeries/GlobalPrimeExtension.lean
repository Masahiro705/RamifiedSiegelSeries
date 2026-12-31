module

public import RamifiedSiegelSeries.GlobalPrimeMatrix
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Meromorphic transfer from a spherical series to the three level-p cusps
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.PrimeTwo
open Matrix Finset Filter
open scoped Topology
variable (p : ℕ) [Fact p.Prime]

theorem X_diff : Differentiable ℂ (X p) :=
  (differentiable_const _ |>.mul differentiable_id).const_cpow (.inl (p_ne p))

theorem M_diff (i j : Fin (2+1)) :
    Differentiable ℂ (fun s => Gunji.Trivial.M p (X p s) 2 i j) := by
  simp only [Gunji.Trivial.M_apply,Gunji.Trivial.entry]
  split
  · exact ((((Differentiable.fun_pow (X_diff p) i.val).div_const _).mul_const _).mul_const _).div_const _
  exact differentiable_const _

theorem row_diff (k : ℕ) (j : Fin (2+1)) :
    Differentiable ℂ (fun s => row p (X p s) k j) := by
  induction k generalizing j with
  | zero => simp [row_zero]
  | succ k ih =>
    simp only [row_succ]
    exact Differentiable.fun_sum fun i _ => (ih i).mul (M_diff p i j)

theorem A_diff (i j : Fin 3) : Differentiable ℂ (fun s => A p s i j) :=
  (row_diff p i.val j).div (Differentiable.fun_pow (X_diff p) i.val) (fun s => pow_ne_zero _ (X_ne p s))

theorem det_A_diff : Differentiable ℂ (fun s => (A p s).det) := by
  simp only [det_fin_three]
  have h := A_diff p
  fun_prop

theorem det_A_ne_germ (s : ℂ) : ∀ᶠ t in 𝓝[≠] s, (A p t).det ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (fun t => (A p t).det) Set.univ :=
    fun t _ => (det_A_diff p).analyticAt t
  refine ((ha s trivial).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
  intro h
  have he : (fun t => (A p t).det) = (fun _ => 0) :=
    ha.eq_of_eventuallyEq (fun _ _ => analyticAt_const) h
  exact det_A_ne p (s := 2) (by norm_num [domain₂]) (congrFun he 2)

theorem adj_diff (i j : Fin 3) : Differentiable ℂ (fun s => (A p s).adjugate i j) := by
  have h := A_diff p
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_three] <;> fun_prop

theorem inverse_meromorphic (i j : Fin 3) :
    Meromorphic (fun s => (A p s)⁻¹ i j) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  have hd : Meromorphic (fun s => (A p s).det) :=
    fun s => ((det_A_diff p).analyticAt s).meromorphicAt
  have ha : Meromorphic (fun s => (A p s).adjugate i j) :=
    fun s => ((adj_diff p i j).analyticAt s).meromorphicAt
  exact hd.fun_inv.fun_mul ha

variable (F : Sp 2 ℝ → ℂ → ℂ)

def values (g : Sp 2 ℝ) (s : ℂ) (i : Fin 3) := orbit p F i.val g s

def extension (i : Fin 3) (g : Sp 2 ℝ) (s : ℂ) := ((A p s)⁻¹ *ᵥ values p F g s) i

theorem orbit_eq (hF : ∀ g, ∀ s ∈ domain₂, F g s = series g s)
    (k : ℕ) (g : Sp 2 ℝ) {s : ℂ} (hs : s ∈ domain₂) :
    orbit p F k g s = orbit p series k g s := by
  induction k generalizing g with
  | zero => exact hF g s hs
  | succ k ih => simp only [orbit_succ,ih]

theorem values_eq (hF : ∀ g, ∀ s ∈ domain₂, F g s = series g s)
    (h2 : p ≠ 2) (g : Sp 2 ℝ) {s : ℂ} (hs : s ∈ domain₂) :
    values p F g s = A p s *ᵥ (fun j => levelSeries p 1 j g s) := by
  funext i
  simp only [values,orbit_eq p F hF _ _ hs,mulVec,dotProduct,A,orbitMatrix,of_apply,
    div_mul_eq_mul_div,← Finset.sum_div]
  rw [← orbit_series_eq p h2 _ g hs,mul_div_cancel_left₀ _ (pow_ne_zero _ (X_ne p s))]

theorem extension_eq (hF : ∀ g, ∀ s ∈ domain₂, F g s = series g s)
    (h2 : p ≠ 2) (i : Fin 3) (g : Sp 2 ℝ) {s : ℂ} (hs : s ∈ domain₂) :
    extension p F i g s = levelSeries p 1 i g s := by
  rw [extension,values_eq p F hF h2 g hs,mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_A_ne p hs)),one_mulVec]

theorem orbit_meromorphic (hF : ∀ g, Meromorphic (F g)) (k : ℕ) (g : Sp 2 ℝ) :
    Meromorphic (orbit p F k g) := by
  induction k generalizing g with
  | zero => exact hF g
  | succ k ih =>
    simp only [orbit_succ,classicalUp]
    exact (Meromorphic.fun_sum (fun _ _ => ih _)).fun_div (Meromorphic.const _)

theorem extension_meromorphic (hF : ∀ g, Meromorphic (F g)) (i : Fin 3) (g : Sp 2 ℝ) :
    Meromorphic (extension p F i g) := by
  unfold extension mulVec dotProduct values
  exact Meromorphic.fun_sum (fun j _ => (inverse_meromorphic p i j).fun_mul
    (orbit_meromorphic p F hF j.val g))

end RamifiedSiegelSeries.Spherical.PrimeTwo
