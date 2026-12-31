module

public import RamifiedSiegelSeries.TrivialUnitRow

/-! # Scalar formulas for the unimodular initial condition -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset Insertion
open scoped Classical

variable {m : ℕ} {p : Params}

def raiseParam (p : Params) : Params := { p with T := p.q*p.T }

def disc (p : Params) (u : Fin m → ℂ) : ℂ := (p.z*p.g)^m * ∏ i, u i

theorem disc_sq (hg : p.g ^ 4 = 1) {u : Fin m → ℂ} (hu : ∀ i, u i ^ 2 = 1)
    (hm : m%2 ≠ 1) : disc p u ^ 2 = p.q^m := by
  have hs : (∏ i, u i)^2 = 1 := by rw [← prod_pow]; simp [hu]
  rw [disc,mul_pow,hs,mul_one,← pow_mul,mul_pow,
    show p.g^(m*2) = 1 by rw [show m*2 = 4*(m/2) by omega,pow_mul,hg,one_pow],mul_one,
    Params.q,← pow_mul,mul_comm m]

theorem unitFactor_parity (hz : p.z ≠ 0) (hπ : p.pi = 1) (u : Fin m → ℂ) (v : ℂ) :
    unitFactor p u v = if m%2 = 1 then
        disc p (Fin.cons v u) * p.T
      else -(disc p u * p.T) := by
  simp only [unitFactor,Insertion.P,Pi.zero_apply,sum_const_zero,zero_add,pow_one,hπ,
    one_mul,Nat.sub_zero,show 1%2 = 1 by decide,ite_true,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,V,Insertion.L,Params.q,mul_pow,disc,pow_add p.z m 2,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ]
  by_cases h : m%2 = 1
  · rw [ite_eq_right (by omega),ite_eq_left h,pow_succ _ m,pow_succ _ m]
    field_simp
  rw [ite_eq_left (by omega),ite_eq_right h]
  field_simp

def ratio (p : Params) (u : Fin m → ℂ) (Y : ℂ) :=
  1 + (if m%2 = 1 then 0 else (p.q-1)*disc p u*p.T*Y) - p.q^(m+1)*p.T^2*Y^2

theorem ratio_cons (hz : p.z ≠ 0) (hg : p.g^4 = 1) (hπ : p.pi = 1)
    {u : Fin m → ℂ} (hu : ∀ i, u i ^ 2 = 1) {v : ℂ} (hv : v^2 = 1) (Y : ℂ) :
    (1+unitFactor (raiseParam p) u v * Y) * ratio p u Y =
      ratio p (Fin.cons v u) Y * (1+unitFactor p u v * Y) := by
  rw [unitFactor_parity hz hπ, unitFactor_parity (p := raiseParam p) hz hπ,
    ratio,ratio,show (raiseParam p).T = p.q * p.T from rfl,
    show disc (raiseParam p) u = disc p u from rfl,
    show disc (raiseParam p) (Fin.cons v u) = disc p (Fin.cons v u) from rfl]
  by_cases h : m%2 = 1
  · have hc : ∀ i, (Fin.cons v u : Fin (m+1) → ℂ) i ^ 2 = 1 := by
      intro i; cases i using Fin.cases <;> simp [hu,hv]
    simp only [ite_eq_left h,ite_eq_right (show (m+1)%2 ≠ 1 by omega),pow_succ p.q (m+1),
      ← disc_sq hg hc (by omega)]
    ring
  simp only [ite_eq_right h,ite_eq_left (show (m+1)%2 = 1 by omega),pow_succ p.q (m+1),
    pow_succ p.q m,← disc_sq hg hu h]
  ring

theorem unit_coefficient (hz : p.z ≠ 0) (hπ : p.pi = 1)
    (u : Fin m → ℂ) (v Y : ℂ) :
    (1-p.q^(m+2)*p.T^2) * (1+unitFactor p u v*Y) + stepCoefficient p u v 0 0 * Y =
      ratio p u Y + p.q^(m+1)*p.T^2*(Y-1)*(Y+p.q) := by
  have h₁ : Insertion.P p 0 u 1 = p.T * disc p u * p.q := by
    simp only [Insertion.P,Pi.zero_apply,sum_const_zero,zero_add,pow_one,hπ,
      one_mul,Nat.sub_zero,show 1%2 = 1 by decide,ite_true,prod_mul_distrib,prod_const,card_univ,
      Fintype.card_fin,Params.q,mul_pow,disc,pow_add]
    ring
  have h₂ : Insertion.P p 0 u 2 = p.T^2 * p.q^(m+2) := by
    simp [Insertion.P,Params.q,hπ,pow_mul]
  have hr : r (0 : Fin m → ℕ) 1 = m := by simp [r]
  have hr' : r (0 : Fin m → ℕ) 2 = 0 := by simp [r]
  simp only [stepCoefficient,unitFactor,ratio,zero_add,hr,hr',h₁,h₂,U,V,
    show 1%2 = 1 by decide,ite_true]
  have hq : p.q ≠ 0 := pow_ne_zero 2 hz
  by_cases h : m%2 = 1
  · simp only [ite_eq_left h,ite_eq_right (show (m+1)%2 ≠ 1 by omega),
      pow_succ p.q (m+1)]
    field_simp
    ring
  simp only [ite_eq_right h,ite_eq_left (show (m+1)%2 = 1 by omega),pow_succ p.q (m+1)]
  field_simp
  ring

end RamifiedSiegelSeries.Local.Trivial
