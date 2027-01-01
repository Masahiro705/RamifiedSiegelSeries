module

public import RamifiedSiegelSeries.ExplicitDifference
public import RamifiedSiegelSeries.ModuleBasic

/-!
# Polynomial factors supplied by a single varying Jordan component

Changing a unit sign at a fixed depth isolates a monomial when the number
of active odd Gauss sums at that depth is even. If this cannot happen, the
two consecutive one-step differences have a linear combination isolating
the wall of the previous rank. The calculation at T = 0 instead uses the
lowest coefficient of the first one-step difference.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Insertion Polynomial SiegelModule
open scoped Classical

variable {m : ℕ}

def depthMonomial (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (d : ℕ) : ℂ[X] :=
  C (Insertion.P {p with T := 1} A u d) * X^d

private theorem depthMonomial_eval (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (d : ℕ)
    (t : ℂ) :
    (depthMonomial p A u d).eval t = Insertion.P {p with T := t} A u d := by
  simp only [depthMonomial,eval_mul,eval_C,eval_pow,eval_X,Insertion.P,mul_one,mul_pow]
  ring

/-- Polynomial multiplier for a one-step difference of integral rows. -/
def moduleStep (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (v : ℂ) (e : ℕ) : ℂ[X] :=
  depthMonomial p A u (e+1) * C (U p (r A (e+1)) - V p (r A (e+1)) v) +
    depthMonomial p A u (e+2) * C (V p (r A (e+2)) v)

theorem moduleStep_eval (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (v : ℂ) (e : ℕ)
    (t : ℂ) :
    (moduleStep p A u v e).eval t = oneStepCoeff {p with T := t} A u v e := by
  simp only [moduleStep,eval_add,eval_mul,eval_C,depthMonomial_eval,oneStepCoeff]
  rfl

/-- Polynomial multiplier when two unit parts at the same depth are compared. -/
def moduleSign (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (v v' : ℂ) (e : ℕ) : ℂ[X] :=
  depthMonomial p A u (e+1) * C (V p (r A (e+1)) v - V p (r A (e+1)) v')

theorem moduleSign_eval (p : Params) (A : Fin m → ℕ) (u : Fin m → ℂ) (v v' : ℂ) (e : ℕ)
    (t : ℂ) :
    (moduleSign p A u v v' e).eval t =
      Insertion.P {p with T := t} A u (e+1) * (V p (r A (e+1)) v - V p (r A (e+1)) v') := by
  rw [moduleSign,eval_mul,eval_C,depthMonomial_eval]

private theorem module_r_parity {A : Fin m → ℕ} {d : ℕ} (hA : ∀ i, A i ≤ d) :
    (r A d + ∑ i, A i) % 2 = (m*d)%2 := by
  have h : r A d + (∑ i, A i) + 2 * (∑ i, (d-A i)/2) = m*d := by
    rw [r, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _i : Fin m, d := by
        refine sum_congr rfl fun i _ => ?_
        have := hA i
        split <;> omega
      _ = _ := by simp
  omega

section

variable {p : Params} {A : Fin m → ℕ} {u : Fin m → ℂ}
    {M : Submodule ℂ[X] Row} {w : Row}
    (hz : p.z ≠ 0) (hg : p.g ≠ 0) (hpi : p.pi^2 = 1) (hu : ∀ i, u i ≠ 0)

include hz hg hpi hu

private theorem moduleP_ne (A : Fin m → ℕ) (d : ℕ) :
    Insertion.P {p with T := 1} A u d ≠ 0 := by
  have hπ : p.pi ≠ 0 := fun h => by simp [h] at hpi
  simp only [Insertion.P,mul_one]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hπ) (pow_ne_zero _ hz))
    (prod_ne_zero_iff.mpr fun i _ => ?_)
  split
  · exact mul_ne_zero hg (hu i)
  exact one_ne_zero

omit hz hg hpi hu in
private theorem strip_factor {f : ℂ[X]} {c : ℂ} (hc : c ≠ 0)
    (h : (C c * f) • w ∈ M) : f • w ∈ M := by
  have H := M.smul_mem (C c⁻¹) h
  rwa [← mul_smul,← mul_assoc, ← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at H

theorem moduleStep_zero (h : moduleStep p A u 1 0 • w ∈ M) :
    ∃ P : ℂ[X], P.eval 0 ≠ 0 ∧ (X*P) • w ∈ M := by
  let a := Insertion.P {p with T := 1} A u 1
  let b := Insertion.P {p with T := 1} A u 2
  let c := U p (r A 1) - V p (r A 1) 1
  let d := V p (r A 2) 1
  have ha : a ≠ 0 := moduleP_ne hz hg hpi hu _ _
  have hc : c ≠ 0 := by
    dsimp only [c,U,V,Insertion.L]
    split
    · simp
    · simp [hz,hg]
  refine ⟨C (a*c) + C (b*d)*X, by simp [ha,hc], ?_⟩
  have he : X * (C (a*c) + C (b*d)*X) = moduleStep p A u 1 0 := by
    simp only [map_mul,moduleStep,depthMonomial,a,b,c,d]
    ring
  rwa [he]

theorem moduleSign_mem
    (hs : ∀ e : ℕ, (∀ i, A i ≤ e) → moduleSign p A u 1 (-1) e • w ∈ M)
    (h : m%2=1 ∨ (∑ i, A i)%2=0) :
    ∃ k : ℕ, (X:ℂ[X])^k • w ∈ M := by
  let s := ∑ i, A i
  let e := 2*s+(if s%2 = 0 then 1 else 0)
  have hA (i : Fin m) : A i ≤ e := by
    have : A i ≤ s := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold e
    omega
  have hr : r A (e+1)%2 ≠ 1 := by
    have hr := module_r_parity (d := e+1) (fun i => (hA i).trans (Nat.le_succ _))
    rw [Nat.mul_mod m (e+1)] at hr
    change m%2=1 ∨ s%2=0 at h
    change (r A (e+1) + s)%2 = _ at hr
    by_cases hs0 : s%2=0
    · rw [show (e+1)%2 = 0 by unfold e; simp [hs0]; omega, mul_zero] at hr
      omega
    · rw [h.resolve_right hs0, show (e+1)%2 = 1 by unfold e; simp [hs0]] at hr
      omega
  have hc : V p (r A (e+1)) 1 - V p (r A (e+1)) (-1) ≠ 0 := by
    have h₁ : p.z⁻¹ * p.g ≠ 0 := mul_ne_zero (inv_ne_zero hz) hg
    simp only [V,hr,ite_false,Insertion.L,mul_one,mul_neg,sub_neg_eq_add,← two_mul]
    exact mul_ne_zero (by norm_num) h₁
  have HH := hs e hA
  rw [moduleSign,depthMonomial,mul_right_comm, ← map_mul] at HH
  exact ⟨e+1,strip_factor (mul_ne_zero (moduleP_ne hz hg hpi hu A (e+1)) hc) HH⟩

theorem moduleStep_even_odd
    (hs : ∀ e : ℕ, (∀ i, A i ≤ e+1) → ∀ v : ℂ, v^2=1 → moduleStep p A u v e • w ∈ M)
    (hm : m%2=0) (ha : (∑ i, A i)%2=1) :
    ∃ k : ℕ, ((X:ℂ[X])^k * (1 - C (p.q^m) * X^2)) • w ∈ M := by
  let e := ∑ i, A i
  have hA (i : Fin m) : A i ≤ e := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have odd (d : ℕ) (hd : e ≤ d) : r A d % 2 = 1 := by
    have h := module_r_parity (d := d) (fun i => (hA i).trans hd)
    rw [Nat.mul_mod m d,hm,zero_mul] at h
    omega
  have hq : p.q ≠ 0 := pow_ne_zero _ hz
  have step (j : ℕ) (hj : e ≤ j) :
      (depthMonomial p A u (j+1) - depthMonomial p A u (j+2)*C p.q⁻¹) • w ∈ M := by
    have HH := hs j (fun i => (hA i).trans (by omega)) 1 (by simp)
    simpa only [moduleStep,U,V,odd (j+1) (by omega),odd (j+2) (by omega),ite_true,
      sub_neg_eq_add, sub_add_cancel, map_one, mul_one, map_neg, mul_neg, ← sub_eq_add_neg] using HH
  have H := M.add_mem (step e le_rfl) (M.smul_mem (C p.q⁻¹) (step (e+1) (by omega)))
  rw [← mul_smul, ← add_smul] at H
  let a := Insertion.P {p with T := 1} A u (e+1)
  have hshift : Insertion.P {p with T := 1} A u (e+1+2) = a * p.q ^ (m+2) := by
    rw [P_add_two _ _ (show ({p with T := 1} : Params).pi ^ 2 = 1 from hpi)
      (fun i => (hA i).trans (Nat.le_succ _))]
    simp [a, Params.q]
  have hid : depthMonomial p A u (e+1) - depthMonomial p A u (e+2)*C p.q⁻¹ +
        C p.q⁻¹ * (depthMonomial p A u (e+1+1) - depthMonomial p A u (e+1+2)*C p.q⁻¹) =
      C a * (X^(e+1) * (1 - C (p.q^m) * X^2)) := by
    simp only [depthMonomial,hshift, pow_add p.q m 2, map_mul, map_pow]
    have hc : (C p.q⁻¹ : ℂ[X]) * C p.q = 1 := by rw [← map_mul,inv_mul_cancel₀ hq,map_one]
    change C a * X^(e+1) - _ + _ = _
    linear_combination (-(C a * X^(e+1+2) * C p.q ^ m) *
      (C p.q⁻¹ * C p.q + 1)) * hc
  rw [hid] at H
  exact ⟨e+1,strip_factor (moduleP_ne hz hg hpi hu A (e+1)) H⟩

end

open Matrix MeasureTheory

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ ω : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O F] {e : ℕ} {z : ℂ} {p : Params}
    {A : Fin m → ℕ} {α : Fin m → O} {a b : O}

/-- For two distinct unit parts, the difference on level e+1 is entirely
supported on invertible pivots. -/
theorem levelDifference_sign [∀ k, Fintype (Level π k)]
    (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (hχ : TameQuadratic π χ)
    (hq : p.q = (Nat.card (Level π 1) : ℂ))
    (hg : p.z * p.g = rankOneGauss hψ χ (-1))
    (hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T)
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hb : IsUnit b) (hA : ∀ i, A i ≤ e) :
    levelDifference hψ χ (diagonalData π A α) (π^e*b) (π^e*a) (e+1) =
      Insertion.P p A (signs χ α) (e+1) *
        (V p (r A (e+1)) (χ (algebraMap O F (-a))) -
          V p (r A (e+1)) (χ (algebraMap O F (-b)))) := by
  have hq0 : p.q ≠ 0 := hq.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsum : levelDifference hψ χ (diagonalData π A α) (π^e*b) (π^e*a) (e+1) =
      ∑ x, if firstResidue π e x = 0 then 0
        else shellTerm hψ χ (diagonalData π A α) (π^e*b) (π^e*a) (e+1) (id x) := by
    rw [levelDifference,differenceFactor]
    refine sum_congr rfl fun x _ => ?_
    split
    · rename_i hx
      have hzero (c : O) : residue π (e+1) (π^e*c) * x = 0 := by
        rw [mul_comm (π^e), map_mul, map_pow, mul_assoc,
          (residue_annihilator hψ.ne e x).mpr ((firstResidue_eq_zero _ _ _).mp hx),mul_zero]
      rw [hzero,hzero,sub_self,zero_mul,zero_mul]
    · rfl
  have H := gaussian_layer hp ht hψ hχ hq hg hpi hα
    (fun i => (hA i).trans (Nat.le_succ _)) le_rfl id Function.injective_id
    (by simp) (by simp) (π^e*b) (π^e*a)
  rw [layerSum_edge hp hψ hχ hq hg _ _ ha,layerSum_edge hp hψ hχ hq hg _ _ hb,
    ← mul_sub, mul_left_comm] at H
  rw [hsum]
  apply mul_right_cancel₀ (pow_ne_zero (e+1) hq0)
  exact H.trans (mul_comm _ _)

variable [Finite (Level π 1)]

theorem differenceCoeff_sign (hp : Irreducible π) (ht : IsUnit (2:O))
    (hψ : ConductorZero π ψ) (hω : TameQuadratic π ω)
    (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hb : IsUnit b)
    (hA : ∀ i, A i ≤ e) (σ : ℂ) :
    differenceCoeff hp hψ ω σ (diagonalData π A α) (π^e*b) (π^e*a) e =
      (moduleSign (seriesParams hψ ω z 0) A (signs ω α)
        (ω (algebraMap O F (-a))) (ω (algebraMap O F (-b))) e).eval
          ((Nat.card (Level π 1) : ℂ)^(-σ)) := by
  let _ : ∀ k, Fintype (Level π k) := fun k => @Fintype.ofFinite _ (level_finite hp.ne_zero k)
  let χ := centered π ω m (center m σ)
  let p := seriesParams hψ ω z σ
  have hz0 : z ≠ 0 := fun h => (hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (by simp [h])
  have hc := hω.inducing_tame hp (inverseNorm_spec F hp) m (center m σ)
  have he (u : O) (hu : IsUnit u) : χ (algebraMap O F u) = ω (algebraMap O F u) :=
    inducing_unit (inverseNorm_spec F hp) _ _ hu
  have hg : p.z * p.g = rankOneGauss hψ χ (-1) := by
    rw [rankOneGauss_eq (χ := ω) hp hψ he]
    change z * (rankOneGauss hψ ω (-1) / z) = _
    exact mul_div_cancel₀ _ hz0
  have hpi : (χ (algebraMap O F π))⁻¹ = p.pi * p.T := by
    dsimp only [χ]
    rw [centered_shift _ _ _ hψ.map_ne, (inverseNorm_spec F hp).2.2,
      Complex.ofReal_natCast,mul_inv]
    simp [p,seriesParams,Complex.cpow_neg]
  have hu : signs χ α = signs ω α := funext fun i => he _ (hα i).neg
  have H := levelDifference_sign hp ht hψ (χ := χ) hc (p := p) hz hg hpi hα ha hb hA
  rw [hu,he _ ha.neg,he _ hb.neg] at H
  rw [moduleSign_eval]
  exact H

/-- A sign difference of two actual uncentered series. This is the
same-exponent analogue of the one-step formula. -/
theorem siegel_sign_step [MeasurableSpace F] [MeasurableAdd₂ F]
    {μ : Measure (Sym2 (Fin (m+1)) → F)} {ν : Measure (Sym2 (Fin m) → F)}
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
    (hl : MeasurableSet (haarLattice O F (m+1))) (hv : μ (haarLattice O F (m+1)) = 1)
    (hl' : MeasurableSet (haarLattice O F m)) (hv' : ν (haarLattice O F m) = 1)
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hω : TameQuadratic π ω) (hz : z^2 = (Nat.card (Level π 1) : ℂ))
    (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hb : IsUnit b)
    (hA : ∀ i, A i ≤ e) (σ : ℂ) (t : Fin (m+1)) :
    uncenteredSeries π μ ψ (raiseForm π A α a e) ω σ t.castSucc -
      uncenteredSeries π μ ψ (raiseForm π A α b e) ω σ t.castSucc =
      (moduleSign (seriesParams hψ ω z 0) A (signs ω α)
        (ω (algebraMap O F (-a))) (ω (algebraMap O F (-b))) e).eval
          ((Nat.card (Level π 1) : ℂ)^(-σ)) *
      uncenteredSeries π ν ψ (diagonal (diagonalData π A α)) ω σ t := by
  have hdiv (i : Fin m) : diagonalData π A α i ∣ π^e :=
    (hα i).dvd_mul_right.mp (mul_dvd_mul_right (pow_dvd_pow π (hA i)) _)
  have hd : π^e ∣ π^e*a - π^e*b := dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  rw [← differenceCoeff_sign hp ht hψ hω hz hα ha hb hA]
  exact siegel_difference hl hv hl' hv' hp ht hψ hω hd
    (fun i => (hdiv i).trans (pow_dvd_pow _ (Nat.le_succ _))) hdiv
    (hb.dvd_mul_right.mp dvd_rfl) (ha.dvd_mul_right.mp dvd_rfl) σ t

end RamifiedSiegelSeries.Local
