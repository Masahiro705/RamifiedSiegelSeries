module

public import RamifiedSiegelSeries.OddProduct

/-! # A single terminating kernel for all four parity blocks

Read column j backwards, as r = n - j. The nonzero positions have
i = 2I + e and r = 2R + e. The variable t is u q / Q, with Q = qⁿ.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset

def headFactor (q t : ℂ) (r : ℕ) : ℂ :=
  cPoch (q^2) q r / cPoch (q^2) (q*t) r

namespace Full

def g (q : ℂ) (i : ℕ) := (q^2)^i
def b (q : ℂ) := (q^2)⁻¹

def tailFactor (q t : ℂ) (m k : ℕ) :=
  headFactor q t m / cPoch (b q) (g q m / q) k

def term (q Q t : ℂ) (I R e k : ℕ) :=
  (b q)^k * cPoch (b q) (t*Q^2) k * cPoch (b q) (1/t) k *
  cPoch (b q) (g q I) k * cPoch (b q) (g q R) k /
  (cPoch (b q) (b q) k * cPoch (b q) (Q/q) k * cPoch (b q) Q (k+e)) *
  tailFactor q t (I+R+e) k

def series (q Q t : ℂ) (n I R e : ℕ) :=
  ∑ k ∈ range (n+1), term q Q t I R e k

def kernel (q Q t : ℂ) (n i r : ℕ) :=
  if i%2 = r%2 then
    t^(i/2) * (1-t*Q)^(i%2) * series q Q t n (i/2) (r/2) (i%2)
  else 0

def Recurrence (q Q t : ℂ) (n : ℕ) : Prop :=
  ∀ i r : ℕ, i < n → r ≤ n →
    (q^i-1)*kernel q Q t n (i-1) r + (Q-q^i)*kernel q Q t n (i+1) r =
    (Q/q^r-1)*kernel q Q t n i (r+1) + (Q-Q/q^r)*kernel q Q t n i (r-1)

end Full
end RamifiedSiegelSeries
