module

public import RamifiedSiegelSeries.FlagArithmeticPlane

/-! # The two adjacent Plücker evaluations on a symplectic quotient -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag.Arithmetic
open Matrix Local Local.PadicModel Elliptic
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

abbrev V (p : ℕ) := Ix 2 → ZMod p

def alt (x y : V p) : ZMod p :=
  x (.inl 0) * y (.inr 0) - x (.inr 0) * y (.inl 0) +
  x (.inl 1) * y (.inr 1) - x (.inr 1) * y (.inl 1)

def arc (x l : V p) (i j : Ix 2) := x i * l j - x j * l i
def up (x l : V p) := arc x l (.inl 0) (.inl 1)
def mid (x l : V p) (i : Fin 2) := arc x l (.inl i) (.inr (1-i))
def low (x l : V p) := arc x l (.inr 0) (.inr 1)

def row (p : ℕ) (l : Line) (r : Ix 2) : V p :=
  fun j => ((frame l).val r j : ZMod p)

abbrev X (p : ℕ) (l : Line) := row p l (.inl 0)
abbrev Y (p : ℕ) (l : Line) := row p l (.inr 0)
abbrev L (p : ℕ) (l : Line) := row p l (.inr 1)

lemma L_eq (l : Line) (j : Ix 2) : L p l j = (l.val j : ZMod p) := by
  rw [← frame_spec l]
  rfl

lemma alt_row (p : ℕ) [Fact p.Prime] (l : Line) (i j : Ix 2) :
    alt (row p l i) (row p l j) = -J _ (ZMod p) i j := by
  have h := congrArg (fun M => M i j) (SymplecticGroup.mem_iff.mp
    (cast_symplectic (ZMod p) (frame l)))
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,J,Matrix.one_apply] at h
  simp [alt,row,J]
  linear_combination -h

lemma alt_xy (p : ℕ) [Fact p.Prime] (l : Line) : alt (X p l) (Y p l) = 1 := by
  rw [alt_row]
  simp [J]

lemma alt_xl (p : ℕ) [Fact p.Prime] (l : Line) : alt (X p l) (L p l) = 0 := by
  rw [alt_row]
  simp [J]

lemma alt_yl (p : ℕ) [Fact p.Prime] (l : Line) : alt (Y p l) (L p l) = 0 := by
  rw [alt_row]
  simp [J]

theorem alt_nonzero (p : ℕ) [Fact p.Prime] (l : Line) (hv : vertical p l) :
    ∃ i : Fin 2, L p l (.inr (1-i)) ≠ 0 := by
  have h := alt_row p l (.inl 1) (.inr 1)
  rw [show -J (Fin 2) (ZMod p) (.inl 1) (.inr 1) = 1 by simp [J]] at h
  by_contra! he
  have h₀ : L p l (.inr 0) = 0 := he 1
  have h₁ : L p l (.inr 1) = 0 := he 0
  change alt _ (L p l) = 1 at h
  rw [alt,h₀,h₁,L_eq,L_eq,hv,hv] at h
  simp at h

theorem det_upper {x y l : V p} (hxy : alt x y = 1) (hx : alt x l = 0)
    (hy : alt y l = 0) (he : legendre p (-1) = 1) (i : Fin 2) (hi : l (.inl i) ≠ 0) :
    legendre p (up x l * mid y l i - up y l * mid x l i) = 1 := by
  unfold alt at hxy hx hy
  fin_cases i
  · have h : up x l * mid y l 0 - up y l * mid x l 0 = l (.inl 0)^2 := by
      change up x l * arc y l (.inl 0) (.inr 1) - up y l * arc x l (.inl 0) (.inr 1) = _
      unfold up arc
      linear_combination l (.inl 0)^2 * hxy + l (.inl 0)*x (.inl 0) * hy - l (.inl 0)*y (.inl 0)*hx
    exact (congrArg (legendre p) h).trans (sym_sq hi)
  · have h : up x l * mid y l 1 - up y l * mid x l 1 = (-1)*l (.inl 1)^2 := by
      change up x l * arc y l (.inl 1) (.inr 0) - up y l * arc x l (.inl 1) (.inr 0) = _
      unfold up arc
      linear_combination -l (.inl 1)^2 * hxy - l (.inl 1)*x (.inl 1) * hy + l (.inl 1)*y (.inl 1)*hx
    change l (.inl 1) ≠ 0 at hi
    exact (congrArg (legendre p) h).trans (by rw [legendre_mul,he,sym_sq hi,one_mul])

theorem det_lower {x y l : V p} (hxy : alt x y = 1) (hx : alt x l = 0)
    (hy : alt y l = 0) (he : legendre p (-1) = 1) (i : Fin 2) (hi : l (.inr (1-i)) ≠ 0) :
    legendre p (mid x l i * low y l - mid y l i * low x l) = 1 := by
  unfold alt at hxy hx hy
  fin_cases i
  · have h : mid x l 0 * low y l - mid y l 0 * low x l = l (.inr 1)^2 := by
      change arc x l (.inl 0) (.inr 1) * low y l - arc y l (.inl 0) (.inr 1) * low x l = _
      unfold low arc
      linear_combination l (.inr 1)^2 * hxy + l (.inr 1)*x (.inr 1) * hy - l (.inr 1)*y (.inr 1)*hx
    exact (congrArg (legendre p) h).trans (sym_sq hi)
  · have h : mid x l 1 * low y l - mid y l 1 * low x l = (-1)*l (.inr 0)^2 := by
      change arc x l (.inl 1) (.inr 0) * low y l - arc y l (.inl 1) (.inr 0) * low x l = _
      unfold low arc
      linear_combination -l (.inr 0)^2 * hxy - l (.inr 0)*x (.inr 0) * hy + l (.inr 0)*y (.inr 0)*hx
    change l (.inr 0) ≠ 0 at hi
    exact (congrArg (legendre p) h).trans (by rw [legendre_mul,he,sym_sq hi,one_mul])

end RamifiedSiegelSeries.Spherical.Flag.Arithmetic
