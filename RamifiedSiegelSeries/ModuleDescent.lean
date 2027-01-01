module

public import RamifiedSiegelSeries.ModuleBasic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Descent in the degree of the Siegel series

We work in the ambient sequence module, where the last nonzero slot at rank
`n` is the coefficient of `Y^0`. Saturation only clears powers of the local
variable. The proof keeps the exceptional quadratic factors intact.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule
open Polynomial Finset
open scoped Classical

variable {M : Submodule ℂ[X] Row} {u v : Row} {q G : ℂ} {m n : ℕ}

theorem sat_of_mem (h : u ∈ M) : Sat M u :=
  ⟨0, by simpa using h⟩

theorem sat_add (hu : Sat M u) (hv : Sat M v) : Sat M (u + v) := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  refine ⟨i+j, ?_⟩
  rw [smul_add]
  apply M.add_mem
  · rw [Nat.add_comm, pow_add, mul_smul]
    exact M.smul_mem _ hi
  · rw [pow_add, mul_smul]
    exact M.smul_mem _ hj

theorem sat_smul (b : ℂ[X]) (hu : Sat M u) : Sat M (b • u) := by
  obtain ⟨k,hk⟩ := hu
  exact ⟨k, by rw [smul_comm]; exact M.smul_mem b hk⟩

theorem sat_cancel (k : ℕ) (h : Sat M ((X : ℂ[X])^k • u)) : Sat M u := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j+k, by rw [pow_add, mul_smul]; exact hj⟩

/-- Transport a whole saturation through an inclusion up to a multiplier. -/
private theorem sat_transfer {N : Submodule ℂ[X] Row} {b : ℂ[X]}
    (h : ∀ w ∈ M, Sat N (b • w)) (hu : Sat M u) : Sat N (b • u) := by
  obtain ⟨k,hk⟩ := hu
  apply sat_cancel k
  rw [smul_comm]
  exact h _ hk

/-- Evaluation at a local parameter `x` and rank marker `y`. -/
private def value (n : ℕ) (v : Row) (x y : ℂ) : ℂ :=
  ∑ t : Fin (n+1), (v t.val).eval x * y^(n-t.val)

private theorem value_smul (n : ℕ) (v : Row) (x y : ℂ) (b : ℂ[X]) :
    value n (b • v) x y = b.eval x * value n v x y := by
  simp only [value, Pi.smul_apply, smul_eq_mul, eval_mul, mul_assoc, mul_sum]

private theorem value_sub (n : ℕ) (u v : Row) (x y : ℂ) :
    value n (u - v) x y = value n u x y - value n v x y := by
  simp only [value, Pi.sub_apply, eval_sub, sub_mul, sum_sub_distrib]

private theorem value_shift (hv : Supported m v) (x y : ℂ) :
    value (m+1) v x y = value m v x y * y := by
  unfold value
  rw [Fin.sum_univ_castSucc, Fin.val_last, hv _ (Nat.lt_succ_self _),
    eval_zero, zero_mul, add_zero, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.val_castSucc, show m+1-i.val = m-i.val+1 by omega, pow_succ, mul_assoc]

/-- The extra zero point puts the constant term on the same footing as the
two signed geometric progressions of roots. -/
private def points (q G : ℂ) (k : ℕ) : Option (Fin k × Bool) → ℂ
  | none => 0
  | some (a, b) => if b then G * q^a.val else -(G * q^a.val)

private theorem point_sq (k : ℕ) (a : Fin k) (b : Bool) :
    (points q G k (some (a,b)))^2 = G^2 * q^(2*a.val) := by
  cases b <;> simp [points, mul_pow, pow_mul, Nat.mul_comm 2]

private theorem points_injective (hq : Function.Injective (fun i : ℕ => q^i))
    (hq0 : q ≠ 0) (hg : G ≠ 0) (k : ℕ) : Function.Injective (points q G k) := by
  have nz (a : Fin k) : G * q^a.val ≠ 0 := mul_ne_zero hg (pow_ne_zero _ hq0)
  rintro (_|⟨a,b⟩) (_|⟨c,d⟩) h
  · rfl
  · cases d <;> simp [points, Ne.symm (nz c), nz c] at h
  · cases b <;> simp [points, nz a] at h
  · have he := congrArg (fun z : ℂ => z^2) h
    rw [point_sq, point_sq] at he
    have ei := hq (mul_left_cancel₀ (pow_ne_zero 2 hg) he)
    have ac : a = c := Fin.ext (by omega)
    subst c
    cases b <;> cases d
    · rfl
    · exact ((nz a) (CharZero.neg_eq_self_iff.mp h)).elim
    · exact ((nz a) (CharZero.neg_eq_self_iff.mp h.symm)).elim
    · rfl

private def fiber (m : ℕ) (v : Row) (x : ℂ) : ℂ[X] :=
  ∑ i ∈ range (m+1), C ((v (m-i)).eval x) * X^i

private theorem fiber_coeff {i : ℕ} (hi : i ≤ m) (v : Row) (x : ℂ) :
    (fiber m v x).coeff i = (v (m-i)).eval x := by
  simp [fiber, hi]

private theorem fiber_eval (m : ℕ) (v : Row) (x y : ℂ) :
    (fiber m v x).eval y = value m v x y := by
  simp only [fiber, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [← sum_range_reflect, ← show ∑ t ∈ range (m+1), (v t).eval x * y^(m-t) =
    value m v x y from sum_range (fun i => (v i).eval x * y^(m-i))]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]

private theorem fiber_zero (hq : Function.Injective (fun i : ℕ => q^i))
    (hq0 : q ≠ 0) (hg : G ≠ 0) {k : ℕ} (hw : v (2*k) = 0) (x : ℂ)
    (hv : ∀ a < k, ∀ y : ℂ, y^2 = G^2 * q^(2*a) → value (2*k) v x y = 0) :
    fiber (2*k) v x = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (points_injective hq hq0 hg k)
  · rintro (_ | ⟨a,b⟩)
    · rw [points, ← coeff_zero_eq_eval_zero, fiber_coeff (Nat.zero_le _), Nat.sub_zero, hw, eval_zero]
    · rw [fiber_eval]
      exact hv a.val a.isLt _ (point_sq _ _ _)
  · have hd : (fiber (2*k) v x).natDegree ≤ 2*k := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega

private theorem wall_dvd {p : ℂ[X]} (hq0 : q ≠ 0) (k : ℕ)
    (h : ∀ x : ℂ, q^(2*k) * x^2 = 1 → p.eval x = 0) : wall q (2*k) ∣ p := by
  let a := (q^k)⁻¹
  have ha0 : a ≠ 0 := inv_ne_zero (pow_ne_zero _ hq0)
  have ha : q^(2*k) * a^2 = 1 := by
    rw [Nat.mul_comm 2, pow_mul, ← mul_pow, show q^k * a = 1 from mul_inv_cancel₀
      (pow_ne_zero _ hq0), one_pow]
  have hd : a ≠ -a := fun he => ha0 (CharZero.neg_eq_self_iff.mp he.symm)
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hd).isUnit
  have h1 : X - C a ∣ p := dvd_iff_isRoot.mpr (h _ ha)
  have h2 : X - C (-a) ∣ p := dvd_iff_isRoot.mpr (h _ (by rwa [neg_sq]))
  refine dvd_trans ?_ (hcop.mul_dvd h1 h2)
  refine ⟨-C (a^2), ?_⟩
  have he : C (q^(2*k)) * C (a^2) = 1 := by rw [← map_mul, ha, map_one]
  rw [map_pow (C : ℂ →+* ℂ[X]) a] at he
  rw [wall, map_neg, map_pow (C : ℂ →+* ℂ[X]) a]
  linear_combination -X^2 * he

private theorem wall_eval_ne_zero (hq : Function.Injective (fun i : ℕ => q^i))
    {x : ℂ} {r : ℕ} (hr : 2*r < m) (hx : q^(2*r) * x^2 = 1) :
    (wall q m).eval x ≠ 0 := by
  simp only [wall, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  intro h
  have hx0 : x^2 ≠ 0 := right_ne_zero_of_mul_eq_one hx
  exact (Nat.ne_of_lt hr) (hq (mul_right_cancel₀ hx0 (hx.trans (sub_eq_zero.mp h))))

private theorem wall_ne_zero (q : ℂ) (m : ℕ) : wall q m ≠ 0 := by
  intro h
  have ht := congrArg (Polynomial.eval (0 : ℂ)) h
  simp [wall] at ht

private theorem descent_sub {b : ℂ[X]} (hu : Vanish q G n u) (hv : Vanish q G n v) :
    Vanish q G n (u - b • v) := by
  intro r a hr hrn ha x y hx hy
  change value n _ x y = 0
  rw [value_sub, value_smul]
  rw [show value n u x y = 0 from hu r a hr hrn ha x y hx hy,
    show value n v x y = 0 from hv r a hr hrn ha x y hx hy, mul_zero, sub_zero]

private theorem descent_sat_vanish (hu : ∀ v ∈ M, Supported n v ∧ Vanish q G n v)
    (hv : Sat M v) : Vanish q G n v := by
  obtain ⟨k,hk⟩ := hv
  intro r a hr hrn ha x y hx hy
  have hh := (hu _ hk).2 r a hr hrn ha x y hx hy
  change value n _ x y = 0 at hh
  rw [value_smul,eval_pow,eval_X] at hh
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hx0)

private theorem descent_shift (hq0 : q ≠ 0) (hg : G ≠ 0) (hs : Supported m v)
    (hv : Vanish q G (m+1) v) (r a : ℕ) (hr : 0 < r) (hrm : 2*r ≤ m) (ha : a < r)
    (x y : ℂ) (hx : q^(2*r) * x^2 = 1) (hy : y^2 = G^2 * q^(2*a)) :
    value m v x y = 0 := by
  have h := hv r a hr (Nat.lt_succ_of_le hrm) ha x y hx hy
  change value (m+1) _ x y = 0 at h
  have hy0 : y ≠ 0 := by
    intro H
    have nz := mul_ne_zero (pow_ne_zero 2 hg) (pow_ne_zero (2*a) hq0)
    exact nz (by rw [← hy,H]; simp)
  rw [value_shift hs] at h
  exact (mul_eq_zero.mp h).resolve_right hy0

/-- At the boundary, the zero constant coefficient supplies the missing
point for interpolation. Dividing by this one factor preserves every
earlier vanishing condition. -/
private theorem descent_divide (hq : Function.Injective (fun i : ℕ => q^i))
    (hq0 : q ≠ 0) (hg : G ≠ 0) (hm : m%2=0) (hs : Supported m v)
    (hv : Vanish q G (m+1) v) (hw : v m = 0) :
    ∃ w : Row, v = wall q m • w ∧ Supported m w ∧ Vanish q G m w := by
  obtain ⟨k,rfl⟩ : ∃ k, m = 2*k := ⟨m/2, by omega⟩
  have hd (i : ℕ) : wall q (2*k) ∣ v i := by
    by_cases hi : i < 2*k
    · apply wall_dvd hq0
      intro x hx
      have hk : 0 < k := by omega
      have h0 := fiber_zero hq hq0 hg hw x (fun a ha y hy =>
        descent_shift hq0 hg hs hv k a hk le_rfl ha x y hx hy)
      have he := fiber_coeff (m := 2*k) (i := 2*k-i) (Nat.sub_le _ _) v x
      rw [h0, coeff_zero, Nat.sub_sub_self (le_of_lt hi)] at he
      exact he.symm
    · have hi0 : v i = 0 := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hi) with he|ht
        · exact he ▸ hw
        · exact hs i ht
      rw [hi0]
      exact dvd_zero _
  choose w h using hd
  have hvw : v = wall q (2*k) • w := funext h
  refine ⟨w, hvw, ?_, ?_⟩
  · intro i hi
    exact (mul_eq_zero.mp ((h i).symm.trans (hs i hi))).resolve_left (wall_ne_zero _ _)
  · intro r a hr hrm ha x y hx hy
    have hval := descent_shift hq0 hg hs hv r a hr (le_of_lt hrm) ha x y hx hy
    rw [hvw,value_smul] at hval
    exact (mul_eq_zero.mp hval).resolve_left (wall_eval_ne_zero hq hrm hx)

/-- The only rank step that introduces a new relation is the step from
even rank `m` to `m+1`. A single row with constant coefficient one lifts
the residual line at each of the two specializations. -/
theorem descent (q G : ℂ) (hq : Function.Injective (fun i : ℕ => q^i))
    (hq0 : q ≠ 0) (hg : G ≠ 0) (M : ℕ → Submodule ℂ[X] Row)
    (hu : ∀ n v, v ∈ M n → Supported n v ∧ Vanish q G n v)
    (h1 : ∀ n, ∃ v ∈ M n, v n = 1)
    (ho : ∀ m, m%2=1 → ∀ v ∈ M m, Sat (M (m+1)) v)
    (he : ∀ m, m%2=0 → ∀ v ∈ M m, Sat (M (m+1)) (wall q m • v))
    (hw : ∀ m, m%2=0 → ∃ v ∈ M m, v m = 1 ∧ Sat (M (m+1)) v)
    (n : ℕ) (v : Row) (hs : Supported n v) (hv : Vanish q G n v) :
    Sat (M n) v := by
  induction n generalizing v with
  | zero =>
    obtain ⟨u,hu0,hc⟩ := h1 0
    have h : v = v 0 • u := by
      funext t
      cases t with
      | zero => simp [hc]
      | succ t => simp [hs _ (Nat.zero_lt_succ t), (hu _ _ hu0).1 _ (Nat.zero_lt_succ t)]
    rw [h]
    exact sat_smul _ (sat_of_mem hu0)
  | succ m ih =>
    obtain ⟨u,hmu,hc⟩ := h1 (m+1)
    let w := v - v (m+1) • u
    have hwv : Vanish q G (m+1) w := descent_sub hv (hu _ _ hmu).2
    have hws : Supported m w := by
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl|hlt
      · simp [w,hc]
      · simp [w,hs i hlt,(hu _ _ hmu).1 i hlt]
    suffices h : Sat (M (m+1)) w by
      simpa only [w, sub_add_cancel] using sat_add h (sat_smul (v (m+1)) (sat_of_mem hmu))
    by_cases hev : m%2=0
    · obtain ⟨z,hmz,hzm,hz⟩ := hw m hev
      let p := w - w m • z
      have hps : Supported m p := by
        intro i hi
        simp [p,hws i hi,(hu _ _ hmz).1 i hi]
      have hpv : Vanish q G (m+1) p :=
        descent_sub hwv (descent_sat_vanish (hu (m+1)) hz)
      have hpc : p m = 0 := by simp [p,hzm]
      obtain ⟨a,hpa,has',hav⟩ := descent_divide hq hq0 hg hev hps hpv hpc
      have hp : Sat (M (m+1)) p := by
        rw [hpa]
        exact sat_transfer (he m hev) (ih a has' hav)
      simpa only [p, sub_add_cancel] using sat_add hp (sat_smul (w m) hz)
    · have hwm : Vanish q G m w := fun r a hr hrm ha x y hx hy =>
        descent_shift hq0 hg hws hwv r a hr (le_of_lt hrm) ha x y hx hy
      obtain ⟨k,hk⟩ := ih w hws hwm
      exact sat_cancel k (ho m (by omega) _ hk)

end RamifiedSiegelSeries.Local.SiegelModule
