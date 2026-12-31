module

public import RamifiedSiegelSeries.GlobalCompareTwo

/-!
# The spherical series and the trivial-character level-p Hecke orbit

The sum of the three cusp weights is one on each integral representative.
All iterates of the classical U operator are computed in the absolutely
convergent region by the corresponding rows of Gunji's matrix.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.PrimeTwo
open Local Local.PadicModel GlobalHecke Finset
variable (p : ℕ) [Fact p.Prime]

private theorem trivial_unit : UnitParameter ℤ_[p] (1 : ℚ_[p] → ℂ) := by
  simp [UnitParameter]

theorem levelSeries_one (j : Fin (2+1)) (g : Sp 2 ℝ) (s : ℂ) :
    levelSeries p 1 j g s = cusp (p:ℤ_[p]) (1 : ℚ_[p] → ℂ) j g s := by
  rw [trivialSeries_eq]
  have hp := PadicInt.irreducible_p (p := p)
  rw [cusp_parameter hp (Trivial.unitParameter ℚ_[p] hp 2 0) (Trivial.tame ℚ_[p] hp 2 0)
    (fun t ht => by rw [Trivial.unit hp _ _ ht,one_pow]) j
    (trivial_unit p) (by simp) (by simp) (fun t ht => Trivial.unit hp _ _ ht)]

theorem sum_finitePart (h2 : p ≠ 2) (v : oriented 2) :
    ∑ j : Fin (2+1), finitePart (standardSection (p:ℤ_[p]) (1:ℚ_[p] → ℂ) j) v = 1 := by
  have hp := PadicInt.irreducible_p (p := p)
  have hf : RamifiedSection (p:ℤ_[p]) 1 (1 : ℚ_[p] → ℂ) (1 : Block 2 ℚ_[p] → ℂ) := by
    simp [RamifiedSection]
  have he := section_expansion hp (two_unit p h2) hf
    (standardSection_standard hp.not_isUnit (trivial_unit p) (by simp) (by simp))
    (cast_symplectic ℚ_[p] (liftFrame v))
  simpa only [finitePart,Pi.one_apply,one_mul] using he.symm

theorem sum_levelSeries (h2 : p ≠ 2) (g : Sp 2 ℝ) {s : ℂ} (hs : s ∈ domain₂) :
    ∑ j : Fin (2+1), levelSeries p 1 j g s = series g s := by
  have h (j : Fin (2+1)) (_ : j ∈ univ) :=
    cusp_summable_two PadicInt.irreducible_p (trivial_unit p) (by simp) (by simp) j g hs
  simp_rw [levelSeries_one,cusp,globalize,weighted]
  rw [← Finset.mul_sum,← Summable.tsum_finsetSum h,series,eisenstein]
  simp only [← Finset.sum_mul,sum_finitePart p h2,one_mul]

def X (s : ℂ) := (p:ℂ)^(2*s)

def orbit (F : Sp 2 ℝ → ℂ → ℂ) : ℕ → Sp 2 ℝ → ℂ → ℂ :=
  Nat.rec (motive := fun _ => Sp 2 ℝ → ℂ → ℂ) F
    (fun _ f g s => classicalUp p (fun x => f x s) g)

theorem orbit_zero (F : Sp 2 ℝ → ℂ → ℂ) : orbit p F 0 = F := rfl

theorem orbit_succ (F : Sp 2 ℝ → ℂ → ℂ) (k : ℕ) :
    orbit p F (k+1) = fun g s => classicalUp p (fun x => orbit p F k x s) g := rfl

def row (P Y : ℂ) : ℕ → Fin (2+1) → ℂ :=
  Nat.rec (motive := fun _ => Fin (2+1) → ℂ) (fun _ => 1)
    (fun _ f j => ∑ i, f i * Gunji.Trivial.M P Y 2 i j)

theorem row_zero (P Y : ℂ) (j : Fin (2+1)) : row P Y 0 j = 1 := rfl

theorem row_succ (P Y : ℂ) (k : ℕ) (j : Fin (2+1)) :
    row P Y (k+1) j = ∑ i, row P Y k i * Gunji.Trivial.M P Y 2 i j := rfl

theorem orbit_series_eq (h2 : p ≠ 2) (k : ℕ) (g : Sp 2 ℝ) {s : ℂ} (hs : s ∈ domain₂) :
    X p s ^ k * orbit p series k g s =
      ∑ j : Fin (2+1), row p (X p s) k j * levelSeries p 1 j g s := by
  induction k generalizing g with
  | zero => simp [row_zero,orbit_zero,sum_levelSeries p h2 g hs]
  | succ k ih =>
    have he : X p s ^ k * orbit p series (k+1) g s =
        ∑ j : Fin (2+1), row p (X p s) k j *
          classicalUp p (fun x => levelSeries p 1 j x s) g := by
      rw [orbit_succ]
      unfold classicalUp
      rw [← mul_div_assoc,Finset.mul_sum]
      simp_rw [ih]
      rw [Finset.sum_comm,Finset.sum_div]
      exact sum_congr rfl fun j _ => by rw [← Finset.mul_sum,mul_div_assoc]
    rw [pow_succ',mul_assoc,he,Finset.mul_sum]
    simp_rw [mul_left_comm (X p s) (row _ _ _ _),X,
      fun i => classicalUp_trivial_two i g p h2 hs]
    simp only [row_succ,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]

end RamifiedSiegelSeries.Spherical.PrimeTwo
