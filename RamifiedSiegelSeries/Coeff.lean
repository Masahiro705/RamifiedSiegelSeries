module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Coefficients of the even restriction of the squared tridiagonal operator. -/

@[expose] public noncomputable section

namespace RamifiedSiegelSeries

def lower (q : ℝ) (i : ℕ) := (q^(2*i)-1)*(q^(2*i)/q-1)

def upper (q : ℝ) (N i : ℕ) := (q^(2*N)-q^(2*i))*(q^(2*N)-q^(2*i)*q)

def middle (q : ℝ) (N i : ℕ) :=
  (q^(2*i)-1)*(q^(2*N)-q^(2*i)/q)+(q^(2*N)-q^(2*i))*(q^(2*i)*q-1)

end RamifiedSiegelSeries
