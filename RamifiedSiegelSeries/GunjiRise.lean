module

public import RamifiedSiegelSeries.GunjiUpBasis

/-! # Raising coefficient in the U(p) eigenbasis -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji

def rise (q X χ β : ℂ) (n i : ℕ) : ℂ :=
  (q^(i+1)-1)*β + b q X χ i (i+2)*(q^n-q^(i+1))/β -
  (q^n-q^(i-1))/β * (if 0 < i then b q X χ (i-1) (i+1) else 0)

end RamifiedSiegelSeries.Gunji
