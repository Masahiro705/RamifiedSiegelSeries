module

public import RamifiedSiegelSeries.GaussianRules

/-! # Closed counts for relative positions of isotropic planes -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Finset AtInfinity

/-- Number of isotropic l-planes for Witt index M. -/
def D (q : ℂ) (M l : ℕ) : ℂ :=
  (∏ a ∈ range l, (q^(2*(M-a))-1)) / fac q l

/-- Formula (11.3) in independent indices. The dimension of the second
plane is k+t+l. Here k is the pairing rank and t the intersection dimension. -/
def valency (q : ℂ) (m i k t l : ℕ) : ℂ :=
  q^(k*(2*m-i-t-l)-(∑ a ∈ range k, a)+(i-k-t)*l) *
    gaussian q i k * gaussian q (i-k) t * D q (m-i) l

end RamifiedSiegelSeries.FiniteFourier
