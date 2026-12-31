module

public import RamifiedSiegelSeries.GlobalFlagLattice
public import RamifiedSiegelSeries.GlobalPrimitive
public import RamifiedSiegelSeries.GlobalCompareFrame

/-! # The two coordinate systems on integral symplectic flags -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Matrix EisensteinSeries

abbrev Prim := ↥(gammaSet 1 1 0)

def lastRow (δ : Sp 2 ℤ) : Ix 2 → ℤ := δ.val (.inr 1)

abbrev Line := ↥(Set.range lastRow)

def frame (l : Line) : Sp 2 ℤ := l.property.choose

theorem frame_spec (l : Line) : lastRow (frame l) = l.val := l.property.choose_spec

def sideRow (δ : Sp 2 ℤ) (t : Elliptic.Coord) : Ix 2 → ℤ :=
  fun j => t 0 * δ.val (.inl 0) j + t 1 * δ.val (.inr 0) j

def wedge (x y : Ix 2 → ℤ) : Vec 2 :=
  fun j => x (j 0) * y (j 1) - x (j 1) * y (j 0)

def side (δ : Sp 2 ℤ) (t : Elliptic.Coord) : Vec 2 :=
  wedge (sideRow δ t) (lastRow δ)

end RamifiedSiegelSeries.Spherical.Flag
