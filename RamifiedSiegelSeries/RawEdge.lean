module

public import RamifiedSiegelSeries.FullEdge
public import RamifiedSiegelSeries.FullTerms

/-!
# The prefactor of the asymmetric series on the two initial rows

The pair `e,d` records the row and column parity. Write
`n = 2*N+e+d`, `i = 2*I+e`, `j = 2*J+d`. For row one the comparison
reduces to row zero in degree one lower, with `u` replaced by `u*q`.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries

open Finset

/-- Scalar shared by all the entries of a fixed parity block. -/
def rawScalar (q u : ℂ) (N e d : ℕ) : ℂ :=
  let b := (q^2)⁻¹
  (q^d/q^e)^N * u⁻¹^N * cPoch b (1/q^(1+2*d)) N /
    cPoch b (q^(2*N+e+d)/(u*q^2)) N * ((1-1/(u*q))^(e*d)/(1-1/u)^(e*d))

/-- The asymmetric prefactor with the powers of β removed. -/
def rawPrefactor (q u : ℂ) (N e d I J : ℕ) : ℂ :=
  let b := (q^2)⁻¹
  let a := q^(2*N)
  let v := u*q^e/q^d
  let D := a*q^(2*e)/q
  rawScalar q u N e d *
    (b^J * cPoch b a J * cPoch b D J / (cPoch b b J * cPoch b (1/q^(1+2*d)) J)) *
    (cPoch b (1/(a*q^(1+2*e))) I / cPoch b (b*q^d/(u*q^e)) I) *
    (cPoch b (v*(q^2)^I) J / cPoch b (D*(q^2)^I) J)

namespace Raw
open Full

variable {q : ℝ} {u : ℂ} {N e d I J R : ℕ}

theorem odd_ne (hq : 1 < q) (N e I J : ℕ) :
    cPoch (b q) ((q : ℂ)^(2*N)*(q : ℂ)^(2*e)/q * g q I) J ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun k _ ↦ ?_
  rw [bg, gm, gm, ← div_eq_mul_inv, div_mul_eq_mul_div, div_div, ← pow_add, ← pow_add, ← pow_succ']
  exact gap' hq (by omega)

private theorem first (hq : 1 < q) (u : ℂ) (N e d J : ℕ) :
    rawPrefactor q u N e d 0 J =
      rawScalar q u N e d *
      FullEdge.coeff q (u * (q : ℂ)^e / (q : ℂ)^d) (1 / (q : ℂ)^(1+2*d)) N J := by
  have hD := odd_ne hq N e 0 J
  simp only [b, g, pow_zero, mul_one] at hD
  simp only [rawPrefactor, FullEdge.coeff, cPoch, Normalization.poch_zero, div_one,
    pow_zero, mul_one, mul_assoc (rawScalar _ _ _ _ _)]
  rw [div_mul_div_comm, mul_assoc _ (Normalization.poch _ (_ / (q : ℂ)) _) (Normalization.poch _ _ _),
    mul_comm (Normalization.poch _ (_ / (q : ℂ)) _) (Normalization.poch _ _ _),
    ← mul_assoc, mul_div_mul_right _ _ hD]

private theorem reverse (hq : 1 < q) (hu : u ≠ 0) (N e d : ℕ) :
    rawScalar q u N e d =
      let v := u * (q : ℂ)^e / (q : ℂ)^d
      cPoch (b q) (1 / (q : ℂ)^(1+2*d)) N /
        (v^N * cPoch ((q : ℂ)^2) ((q : ℂ)^(2*e) / v) N) *
        ((1 - 1/(u*q))/(1 - 1/u))^(e*d) := by
  dsimp only
  have hq0 := nz hq
  have h : cPoch (b q) ((q : ℂ)^(2*N+e+d)/(u*(q : ℂ)^2)) N =
      cPoch ((q : ℂ)^2) ((q : ℂ)^(2*e) / (u * (q : ℂ)^e / (q : ℂ)^d)) N := by
    unfold cPoch Normalization.poch
    rw [← prod_range_reflect (fun r ↦ 1 -
      (q : ℂ)^(2*e) / (u * (q : ℂ)^e / (q : ℂ)^d) * ((q : ℂ)^2)^r)]
    refine prod_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    have hk' : k ≤ N - 1 := by omega
    rw [bg, gm, pow_sub₀ _ (pow_ne_zero 2 hq0) hk', pow_add, pow_add,
      show 2*e = e+e by omega, pow_add _ e, show 2*N = 2*(N-1)+2 by omega, pow_add,
      pow_mul _ _ (N-1), pow_mul _ _ k]
    field_simp
  have hpow : ((q : ℂ)^d / (q : ℂ)^e)^N * u⁻¹^N =
      ((u * (q : ℂ)^e / (q : ℂ)^d)^N)⁻¹ := by
    rw [← mul_pow, ← inv_pow, inv_div]
    congr 1
    field_simp
  unfold rawScalar
  dsimp only
  rw [b] at h ⊢
  rw [hpow, h, div_pow _ _ (e*d)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem scalar_one (hq : 1 < q) (hu : u ≠ 0) (hd : d ≤ 1)
    (hr : Regular q (u*q/(q : ℂ)^(2*N+1+d)) (2*N+1+d)) :
    rawScalar q u N 1 d =
      FullEdge.scalar q (u*q / (q : ℂ)^d) (1 / (q : ℂ)^(1+2*d)) N *
      ((1-u*q)/((q : ℂ)^(2*N+d)*(1-q*(u*q/(q : ℂ)^(2*N+1+d))))) := by
  have hq0 := nz hq
  let v := u*q / (q : ℂ)^d
  let y := 1/v
  have hy : 1-y ≠ 0 := by
    have h := hr N (by omega)
    rw [pow_add, pow_succ, pow_mul _ 2 N] at h
    apply sub_ne_zero.mpr
    intro he
    have he' : v = 1 := by simpa [y] using he
    rw [show q * (u * q / (((q : ℂ)^2)^N * q * (q : ℂ)^d)) * ((q : ℂ)^2)^N = v by
      unfold v; field_simp, he', sub_self] at h
    exact h rfl
  have hs : 1-y*((q : ℂ)^2)^N ≠ 0 := by
    have h := hr 0 (by omega)
    simp only [pow_zero, mul_one] at h
    rw [show q * (u * q / (q : ℂ)^(2*N+1+d)) = (y*((q : ℂ)^2)^N)⁻¹ by
      unfold y v; rw [pow_add, pow_succ, pow_mul]; field_simp] at h
    apply sub_ne_zero.mpr
    intro he
    exact h (by rw [← he, inv_one, sub_self])
  have hshift : (cPoch ((q : ℂ)^2) ((q : ℂ)^2 / v) N)⁻¹ =
      (1-y) / (1-y*((q : ℂ)^2)^N) * (cPoch ((q : ℂ)^2) y N)⁻¹ := by
    have hs' := tshift ((q : ℂ)^2) y N
    rw [show y * (q : ℂ)^2 = (q : ℂ)^2 / v by unfold y; ring] at hs'
    rw [div_eq_mul_inv (1-y), mul_assoc, ← mul_inv, hs', mul_inv (1-y), ← mul_assoc, mul_inv_cancel₀ hy, one_mul]
  have hsign : (1-y) * ((1-1/(u*q))/(1-1/u))^d = 1-1/(u*q) := by
    rcases (show d = 0 ∨ d = 1 by omega) with he | he
    · simp [he, y, v]
    · have hy' : y = 1 / u := by unfold y v; rw [he, pow_one, mul_div_cancel_right₀ _ hq0]
      rw [hy'] at hy ⊢
      rw [he, pow_one, mul_div_cancel₀ _ hy]
  have hp : ((1-1/(u*q)) / (1-y*((q : ℂ)^2)^N)) =
      (1-u*q)/((q : ℂ)^(2*N+d)*(1-q*(u*q/(q : ℂ)^(2*N+1+d)))) := by
    have ht : 1-q*(u*q/(q : ℂ)^(2*N+1+d)) ≠ 0 := by simpa using hr 0 (by omega)
    rw [div_eq_div_iff hs (mul_ne_zero (pow_ne_zero _ hq0) ht)]
    unfold y v
    rw [pow_add, pow_add _ (2*N+1), pow_succ, pow_mul _ 2 N]
    field_simp
    ring
  rw [reverse hq hu, Nat.one_mul, Nat.mul_one, pow_one]
  simp only [FullEdge.scalar, b]
  change cPoch _ _ N / (v^N * cPoch _ ((q : ℂ)^2/v) N) * _ =
    cPoch _ _ N / (v^N * cPoch _ y N) * _
  conv_rhs => rw [← hp, ← hsign]
  simp only [div_eq_mul_inv, mul_inv] at hshift ⊢
  rw [hshift]
  ring

private theorem rev_extend (hq : 1 < q) (n r : ℕ) :
    revWeight q (n+1) (r+1) = revWeight q n r *
      (((q : ℂ)^(n+1)-1)/((q : ℂ)^n*((q : ℂ)^(r+1)-1))) := by
  have hq0 := nz hq
  have hq1 : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using gap hq (show 1 ≠ 0 by decide))
  induction r with
  | zero =>
    rw [revWeight_succ, revWeight_zero, revWeight_zero, pow_zero, div_one, pow_one,
      pow_succ _ n, mul_div_cancel_right₀ _ hq0, mul_sub, mul_one]
  | succ r ih =>
    have h1 : (q : ℂ)^(r+1) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by simpa using gap hq (show r+1 ≠ 0 by omega))
    have h2 : (q : ℂ)^(r+1+1) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by simpa using gap hq (show r+1+1 ≠ 0 by omega))
    have hh (i j : ℕ) : (q : ℂ)^i - (q : ℂ)^i / (q : ℂ)^j =
        (q : ℂ)^i * ((q : ℂ)^j - 1) / (q : ℂ)^j := by field_simp
    rw [revWeight_succ, ih, revWeight_succ q n, hh, hh, mul_assoc, mul_assoc (revWeight q n r)]
    congr 1
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    field_simp [h1, h2]
    rw [pow_succ _ n, pow_succ _ r]
    ring

private theorem head_extend (q t : ℂ) (R : ℕ) :
    headFactor q t (R+1) =
      headFactor q (q^2*t) R * ((1-q^(2*R+1))/(1-q*t)) := by
  have hp : cPoch (q^2) (q*t) (R+1) = cPoch (q^2) (q*(q^2*t)) R * (1-q*t) := by
    unfold cPoch Normalization.poch
    rw [prod_range_succ']
    simp only [pow_zero, mul_one]
    congr 1
    refine prod_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  rw [headFactor, headFactor, hp, ps, ← pow_mul, ← pow_succ', div_mul_div_comm]

private theorem edge_one (hq : 1 < q) (hu : u ≠ 0) (hd : d ≤ 1)
    (hj : J + R = N) (hr : Regular q (u*q/(q : ℂ)^(2*N+1+d)) (2*N+1+d)) :
    rawPrefactor q u N 1 d 0 J =
      let n := 2*N+1+d
      let t := u*q/(q : ℂ)^n
      revWeight q n (2*R+1) * ((1-t*(q : ℂ)^n)/(1-(q : ℂ)^n)) * headFactor q t (R+1) := by
  have hq0 := nz hq
  have hh : 2*N+1+d = 2*N+d+1 := by omega
  have hpq : (q : ℂ)^d = 1 ∨ (q : ℂ)^d = q := by
    rcases (show d = 0 ∨ d = 1 by omega) with h | h <;> simp [h]
  have hw : 1/(q : ℂ)^(1+2*d) = 1/(q * ((q : ℂ)^d)^2) := by
    rw [pow_add, pow_one, Nat.mul_comm 2 d, pow_mul]
  have hw0 : cPoch (((q : ℂ)^2)⁻¹) (1 / (q : ℂ)^(1+2*d)) N ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun k _ ↦ ?_
    rw [one_div, inv_pow, ← mul_inv, ← pow_mul, ← pow_add]
    exact sub_ne_zero.mpr (by simpa using gap hq (show 1+2*d+2*k ≠ 0 by omega))
  have hs : (q : ℂ)^2*(u*q/(q : ℂ)^(2*N+1+d)) = (u*q)*q/(q : ℂ)^(2*N+d) := by
    rw [hh, pow_succ _ (2*N+d)]
    field_simp
  have hreg : ∀ k : ℕ, k < N → 1 - q * (u*q*q/(q : ℂ)^(2*N+d)) * ((q : ℂ)^2)^k ≠ 0 := by
    intro k hk
    have h := hr (k+1) (by omega)
    rw [← hs, show q * ((q : ℂ)^2 * (u*q/(q : ℂ)^(2*N+1+d))) * ((q : ℂ)^2)^k =
      q * (u*q/(q : ℂ)^(2*N+1+d)) * ((q : ℂ)^2)^(k+1) by rw [pow_succ]; ring]
    exact h
  have hb := FullEdge.bridge hq (mul_ne_zero hu hq0) hpq hw (show (q : ℂ)^(2*N+d) =
    (q : ℂ)^d*(q : ℂ)^(2*N) by rw [pow_add, mul_comm]) hw0 hj hreg
  have hr1 : (q : ℂ)^(2*R+1)-1 ≠ 0 := sub_ne_zero.mpr
    (by simpa using gap hq (show 2*R+1 ≠ 0 by omega))
  have hn : 1 - (q : ℂ)^(2*N+1+d) ≠ 0 := sub_ne_zero.mpr
    (by simpa using gap hq (show 0 ≠ 2*N+1+d by omega))
  dsimp only
  rw [first hq, scalar_one hq hu hd hr, pow_one, head_extend, hs, hh,
    rev_extend hq, ← hh, mul_right_comm (FullEdge.scalar _ _ _ _), ← hb, div_mul_cancel₀ _ (pow_ne_zero _ hq0)]
  rw [show 1 - (q : ℂ)^(2*R+1) = -((q : ℂ)^(2*R+1)-1) by ring,
    show (q : ℂ)^(2*N+1+d)-1 = -(1 - (q : ℂ)^(2*N+1+d)) by ring]
  field_simp [hr1, hn]

theorem edge (hq : 1 < q) (hu : u ≠ 0) (he : e ≤ 1) (hd : d ≤ 1)
    (hj : J + R = N) (hr : Regular q (u*q/(q : ℂ)^(2*N+e+d)) (2*N+e+d)) :
    rawPrefactor q u N e d 0 J =
      let n := 2*N+e+d
      let t := u*q/(q : ℂ)^n
      revWeight q n (2*R+e) * ((1-t*(q : ℂ)^n)/(1-(q : ℂ)^n))^e * headFactor q t (R+e) := by
  rcases (show e = 0 ∨ e = 1 by omega) with h | h
  · subst e
    have hpq : (q : ℂ)^d = 1 ∨ (q : ℂ)^d = q := by
      rcases (show d = 0 ∨ d = 1 by omega) with h | h <;> simp [h]
    have hw : 1/(q : ℂ)^(1+2*d) = 1/(q * ((q : ℂ)^d)^2) := by
      rw [pow_add, pow_one, Nat.mul_comm 2 d, pow_mul]
    have hw0 : cPoch (((q : ℂ)^2)⁻¹) (1 / (q : ℂ)^(1+2*d)) N ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun k _ ↦ ?_
      rw [one_div, inv_pow, ← mul_inv, ← pow_mul, ← pow_add]
      exact sub_ne_zero.mpr (by simpa using gap hq (show 1+2*d+2*k ≠ 0 by omega))
    have hreg : ∀ k : ℕ, k < N → 1 - q * (u*q/(q : ℂ)^(2*N+d)) * ((q : ℂ)^2)^k ≠ 0 :=
      fun k hk ↦ hr k (by omega)
    have hb := FullEdge.bridge hq hu hpq hw (show (q : ℂ)^(2*N+d) =
        (q : ℂ)^d*(q : ℂ)^(2*N) by rw [pow_add, mul_comm]) hw0 hj hreg
    dsimp only
    rw [first hq, reverse hq hu]
    simpa only [b, FullEdge.scalar, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, pow_zero, mul_one] using hb.symm
  · subst e
    simpa only [pow_one] using edge_one hq hu hd hj hr

end Raw
end RamifiedSiegelSeries
