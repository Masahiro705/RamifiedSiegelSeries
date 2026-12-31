module

public import RamifiedSiegelSeries.Fiber
public import RamifiedSiegelSeries.RankOne

/-! # Cancellation of every nonzero fiber at sufficient depth

Write m+1 for the level, h for the polar bound and t = m−h.
The quadratic remainder dies if t > h, or if 2 divides π^(t−1).
The second criterion uses a multiple of the doubled quadratic form.
It needs no cancellation of a nonunit in the residue ring.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
variable {R : Type*} [CommRing R] {n m t h c e : ℕ} {π : R}
  {C : Matrix (Fin n) (Fin n) R} {v : Fin n → R} {i : Fin n}

theorem remainder_zero (hp : π^(m+1) = 0) (hm : t+h=m) (ht : 1 ≤ t)
    (hd : h < t ∨ (2:R) ∣ π^(t-1))
    (hv : (C+Cᵀ)*ᵥ v = π^h • Pi.single i 1) :
    (π^t)^2 * quad C v = 0 := by
  rcases hd with hlt | ⟨d, hd⟩
  · rw [← pow_mul, pow_eq_zero_of_le (show m+1 ≤ t*2 by omega) hp, zero_mul]
  calc
    _ = π^(t+1)*π^(t-1)*quad C v := by
      rw [← pow_mul, ← pow_add, show t+1+(t-1)=t*2 by omega]
    _ = π^(t+1)*d*(2*quad C v) := by rw [hd]; ring
    _ = π^(m+1)*d*v i := by
      rw [double_quad C v i _ hv, show m+1=t+1+h by omega, pow_add π (t+1)]
      ring
    _ = 0 := by rw [hp, zero_mul, zero_mul]

theorem shifted_phase (hp : π^(m+1) = 0) (hm : t+h=m) (ht : 1 ≤ t)
    (hd : h < t ∨ (2:R) ∣ π^(t-1))
    (hv : (C+Cᵀ)*ᵥ v = π^h • Pi.single i 1)
    (a : R) (j : Fin n) (S : Sym n R) :
    -pair C (congruence (update (-a*π^t) v j) S).val =
      a*(π^m*S.val i j) + -pair C S.val := by
  have he := remainder_zero hp hm ht hd hv
  have hz : (-a*π^t)^2*S.val j j*quad C v = 0 := by
    rw [mul_pow, mul_right_comm _ (S.val j j), mul_assoc _ ((π^t)^2), he, mul_zero, zero_mul]
  change -pair C (update _ _ _ * S.val * (update _ _ _)ᵀ) = _
  rw [phase _ _ _ _ _ _ _ hv, hz, add_zero, mul_assoc (-a), ← pow_add, hm]
  ring

variable [Fintype R] [DecidableEq R] {ψ : AddChar R ℂ} {W : Sym n R → ℂ}

theorem nonzero_fiber (hp : π^(m+1) = 0) (hm : t+h=m) (ht : 1 ≤ t)
    (hd : h < t ∨ (2:R) ∣ π^(t-1)) (hc : c ≤ t) (hw : Invariant π c W)
    (hψ : Primitive ψ) {B : Matrix (Fin n) (Fin n) R}
    (hv : (C+Cᵀ)*ᵥ v = π^h • Pi.single i 1) {j : Fin n} (hb : B i j ≠ 0) :
    fiber (π^m) B ψ C W = 0 := by
  obtain ⟨a, ha⟩ := hψ _ hb
  have hz : IsNilpotent (-a*π^t) := by
    refine ⟨m+1, ?_⟩
    rw [mul_pow, ← pow_mul, pow_eq_zero_of_le
      (show m+1 ≤ t*(m+1) from Nat.le_mul_of_pos_left _ ht) hp, mul_zero]
  have hs : π^m * (-a*π^t) = 0 := by
    rw [mul_left_comm, ← pow_add, pow_eq_zero_of_le (show m+1 ≤ m+t by omega) hp, mul_zero]
  have hg := update_isUnit hz v j
  refine fiber_cancel hg (update_dvd _ _ _) hs
    (hw _ hg fun k l => ((pow_dvd_pow π hc).mul_left (-a)).trans (update_dvd _ _ _ k l)) ha ?_
  intro S he
  rw [shifted_phase hp hm ht hd hv, ← he, Matrix.smul_apply, smul_eq_mul]

end RamifiedSiegelSeries.Local
