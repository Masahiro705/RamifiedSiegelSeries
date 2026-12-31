module

public import RamifiedSiegelSeries.ShearAverage

/-! # One coordinate of a finite Siegel sum

The parameters at the distinguished coordinate can differ by any element
whose annihilator condition holds. This includes changes of the unit.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset
open scoped Classical

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] {ψ : AddChar R ℂ} {m : ℕ}

def borderSlice (ψ : AddChar R ℂ) (b : Fin m → R) (W : Sym (m+1) R → ℂ)
    (x : R) (y : Fin m → R) : ℂ :=
  ∑ S : Sym m R, W (border x y S) * ψ (-pair (diagonal b) S.val)

omit [Fintype R] [DecidableEq R] in
theorem pair_diag (b : Fin m → R) (S : Matrix (Fin m) (Fin m) R) :
    pair (diagonal b) S = ∑ i, b i * S i i := by
  simp [pair, diagonal_apply, ite_mul]

theorem weightedSum_border (ψ : AddChar R ℂ) (b : Fin m → R) (d : R) (W : Sym (m+1) R → ℂ) :
    weightedSum ψ (diagonal (Fin.cons d b)) W =
      ∑ x : R, ψ (-(d*x)) * ∑ y, borderSlice ψ b W x y := by
  rw [weightedSum, ← Equiv.sum_comp (borderEquiv R m), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [borderSlice, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  change W (border x y S) * ψ (-pair _ (border x y S).val) = _
  rw [pair_diag, pair_diag, Fin.sum_univ_succ]
  simp only [border_zero, border_tail, Fin.cons_zero, Fin.cons_succ, neg_add, AddChar.map_add_eq_mul]
  ring

theorem borderSlice_shift (ψ : AddChar R ℂ) (b : Fin m → R) (x : R)
    {W : Sym (m+1) R → ℂ}
    (hw : ∀ (u : Fin m → R) S, W (congruence (Elim.shear (Fin.cons 0 u) 0) S) = W S)
    (y u : Fin m → R) :
    borderSlice ψ b W x (fun i => y i + u i*x) = ψ (phaseShift b x y u) * borderSlice ψ b W x y := by
  rw [borderSlice, borderSlice, mul_sum]
  symm
  refine Fintype.sum_equiv (shearTailEquiv x y u) _ _ fun S => ?_
  change _ = W (border x _ (shearTail x y u S)) * ψ (-pair _ (shearTail x y u S).val)
  rw [← border_shear, hw u, mul_left_comm, ← AddChar.map_add_eq_mul, pair_diag, pair_diag]
  congr 2
  rw [phaseShift, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [shearTail, of_apply]
  ring

def differenceFactor (ψ : AddChar R ℂ) (b : Fin m → R) (d d' : R) (p : R → ℂ) : ℂ :=
  ∑ x, (ψ (-(d'*x)) - ψ (-(d*x))) * shearFactor ψ b x * p x

theorem weightedSum_difference (hp : Primitive ψ) (ht : IsUnit (2:R))
    (b : Fin m → R) (d d' : R) (p : R → ℂ)
    (hb : ∀ x, d'*x ≠ d*x → ∀ i z, b i*z = 0 → x ∣ z)
    {W : Sym (m+1) R → ℂ} {V : Sym m R → ℂ}
    (hw : ∀ (u : Fin m → R) S, W (congruence (Elim.shear (Fin.cons 0 u) 0) S) = W S)
    (hv : ∀ x : R, x ≠ 0 → ∀ S, W (border x 0 S) = p x * V S) :
    weightedSum ψ (diagonal (Fin.cons d' b)) W - weightedSum ψ (diagonal (Fin.cons d b)) W =
      differenceFactor ψ b d d' p * weightedSum ψ (diagonal b) V := by
  rw [weightedSum_border, weightedSum_border, ← sum_sub_distrib, differenceFactor, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← sub_mul]
  by_cases hx : d'*x = d*x
  · simp [hx]
  have hx' : x ≠ 0 := fun he => hx (by simp [he])
  rw [shear_average hp ht (hb _ hx) (borderSlice ψ b W x) (borderSlice_shift ψ b x hw)]
  have hs : borderSlice ψ b W x 0 = p x * weightedSum ψ (diagonal b) V := by
    simp only [borderSlice, weightedSum, hv _ hx', mul_sum, mul_assoc]
  rw [hs]
  ring

end RamifiedSiegelSeries.Local
