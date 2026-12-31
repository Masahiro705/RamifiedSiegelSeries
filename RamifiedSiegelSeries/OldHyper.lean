module

public import RamifiedSiegelSeries.KernelTerms

/-! # The second, asymmetric hypergeometric presentation

Here the terminating parameters are indexed by `i` and `N-j`.
As in the symmetric presentation, the column weight has been removed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

def oldHyp (q u : ℝ) (N i j k : ℕ) : ℝ :=
  let b := base q
  let a := grid q N
  let x := grid q i
  let y := grid q j
  (poch b (1/(q*a)) i / poch b (b/u) i) *
  (poch b (u*x) j / poch b (a*x/q) j) *
  (b^k * poch b (u*q*a) k * poch b (a/(u*q)) k /
    (poch b (a/q) k * poch b a k * poch b b k)) *
  (poch b x k * poch b (a/y) k / poch b (a*x/q/y) k)

def oldG (q u : ℝ) (N i j : ℕ) : ℝ :=
  ∑ k ∈ range (N+1), oldHyp q u N i j k

namespace Old

def C (q a z : ℝ) := (1-z)*(1-a*q^2*z)*(1-a*q*z)/z
def F (q u a z : ℝ) := (1-u*q*a*z)*(1-a/(u*q)*z)/z

end Old
end RamifiedSiegelSeries
