module

public import RamifiedSiegelSeries.Border

/-! # Cancellation and the Gaussian factor on finite chain rings

Average over *all* integral shears at the chosen level. A second translation,
by an annihilator of the quadratic coefficient, kills every bad orbit.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset
open scoped Classical

variable {R : Type*} [CommRing R] [Fintype R] {ψ : AddChar R ℂ} {m : ℕ}

theorem Primitive.separate (hp : Primitive ψ) {a b : R} (hn : ¬ a ∣ b) :
    ∃ h, a*h = 0 ∧ ψ (b*h) ≠ 1 := by
  by_contra! he
  have h (c : R) : ∑ z, ψ (c*z) = if c = 0 then (Fintype.card R : ℂ) else 0 := by
    by_cases hc : c = 0
    · simp [hc]
    · rw [ite_eq_right hc, orthogonal_scalar hp hc]
  have hz : (∑ z : R, ∑ u : R, ψ ((b-a*u)*z)) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun u _ => orthogonal_scalar hp (fun h => hn ⟨u,sub_eq_zero.mp h⟩)
  have ht : (∑ z : R, ∑ u : R, ψ ((b-a*u)*z)) =
      ∑ z : R, ∑ u : R, ψ ((-(a*z))*u) := by
    refine sum_congr rfl fun z _ => ?_
    simp_rw [show ∀ u : R, (b-a*u)*z = b*z + (-(a*z))*u from fun u => by ring,
      AddChar.map_add_eq_mul, ← mul_sum]
    by_cases hc : a*z = 0
    · rw [he _ hc, one_mul]
    rw [orthogonal_scalar hp (neg_ne_zero.mpr hc), mul_zero]
  rw [ht, sum_comm] at hz
  have hh : ∀ u z : R, -(a*z)*u = -(a*u)*z := fun _ _ => by ring
  simp_rw [hh, h, neg_eq_zero, ← sum_filter, sum_const, nsmul_eq_mul] at hz
  have hc : 0 < #{u : R | a*u = 0} := card_pos.mpr ⟨0,by simp⟩
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) hz

def phaseShift (b : Fin m → R) (x : R) (y u : Fin m → R) : R :=
  ∑ i, -(b i * (2 * y i * u i + x * u i ^ 2))

theorem phaseShift_cancel (hp : Primitive ψ) (ht : IsUnit (2:R))
    {b y : Fin m → R} {x : R} {i : Fin m} (hb : ∀ z, b i*z = 0 → x ∣ z) (hy : ¬ x ∣ y i) :
    ∑ u, ψ (phaseShift b x y u) = 0 := by
  have hn : ¬ b i*x ∣ -(2*b i*y i) := by
    intro he
    have h2 : b i*x ∣ b i*y i := by
      apply (ht.dvd_mul_left).mp
      rw [← mul_assoc]
      exact dvd_neg.mp he
    obtain ⟨d,hd⟩ := h2
    have hz : b i*(y i - x*d) = 0 := by rw [mul_sub, ← mul_assoc, ← hd, sub_self]
    exact hy (by simpa using dvd_add (hb _ hz) (dvd_mul_right x d))
  obtain ⟨h,ha,hψ⟩ := hp.separate hn
  refine vanish_of_translation _ (Equiv.addLeft (Pi.single i h)) hψ fun u => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  rw [← sub_eq_iff_eq_add, phaseShift, phaseShift, ← sum_sub_distrib, sum_eq_single i]
  · simp
    linear_combination -(h + 2 * u i) * ha
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Cardinality of the good orbit divided by the number of shear parameters,
times the unnormalized quadratic exponential sum. -/
def shearFactor (ψ : AddChar R ℂ) (b : Fin m → R) (x : R) : ℂ :=
  (∑ y : Fin m → R, if ∀ i, x ∣ y i then (1:ℂ) else 0) *
    (∑ u : Fin m → R, ψ (phaseShift b x 0 u)) / Fintype.card (Fin m → R)

theorem shear_average (hp : Primitive ψ) (ht : IsUnit (2:R))
    {b : Fin m → R} {x : R}
    (hb : ∀ i z, b i*z = 0 → x ∣ z) (A : (Fin m → R) → ℂ)
    (ha : ∀ y u : Fin m → R, A (fun i => y i + u i*x) = ψ (phaseShift b x y u) * A y) :
    ∑ y, A y = shearFactor ψ b x * A 0 := by
  have h (y : Fin m → R) :
      ∑ u : Fin m → R, A (fun i => y i + u i*x) =
        (if ∀ i, x ∣ y i then (1:ℂ) else 0) *
          ((∑ u, ψ (phaseShift b x 0 u)) * A 0) := by
    split
    · rename_i hy
      choose d hd using hy
      rw [one_mul, sum_mul]
      refine Fintype.sum_equiv (Equiv.addLeft d) _ _ fun u => ?_
      rw [← ha]
      congr 1
      ext i
      simp [hd,mul_add,mul_comm]
    · rename_i hy
      push Not at hy
      obtain ⟨i,hi⟩ := hy
      simp_rw [ha, ← sum_mul, phaseShift_cancel hp ht (hb i) hi, zero_mul]
  have he := congrArg (fun g : (Fin m → R) → ℂ => ∑ y, g y) (funext h)
  rw [sum_comm, ← sum_mul] at he
  have hu (u : Fin m → R) : (∑ y : Fin m → R, A (fun i => y i + u i*x)) = ∑ y, A y :=
    Fintype.sum_equiv (Equiv.addRight (fun i => u i*x)) _ _ fun _ => rfl
  simp_rw [hu, sum_const, card_univ, nsmul_eq_mul] at he
  rw [shearFactor, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm, he, mul_assoc]

end RamifiedSiegelSeries.Local
