module

public import RamifiedSiegelSeries.GunjiUpBasis

/-!
# Reflection of the U(p) spectrum and transfer of intertwiners

For generic X the auxiliary operator singles out each eigenspace. A
matrix intertwining the auxiliary operators therefore has anti-diagonal
support in the eigenbases and intertwines the full quadratic U(p) matrices.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Matrix

variable {p X Y χ : ℂ} {n : ℕ}

theorem τ_twice (i : ℕ) : 2 * τ i = i*(i+1) := by
  have h : 2 ∣ i*(i+1) := by
    by_cases hi : 2 ∣ i
    · exact dvd_mul_of_dvd_left hi _
    exact dvd_mul_of_dvd_right (by omega) _
  exact Nat.mul_div_cancel' h

theorem τ_reflect {i j : ℕ} (he : i+j=n) : (n+1)*i + τ j = τ n + τ i := by
  have hu : 2*((n+1)*i)+j*(j+1) = n*(n+1)+i*(i+1) := by rw [← he]; ring
  have := τ_twice n
  have := τ_twice i
  have := τ_twice j
  omega

theorem d_reflect (hp : p ≠ 0) (hx : X ≠ 0) (hy : Y = p^(n+1)/X) {i j : ℕ} (he : i+j=n) :
    d p Y i = (p^(n+1)/X^2) * d p X j := by
  have hu : p^(n+1) = p^i * p^j * p := by rw [← pow_add,he,pow_succ]
  unfold d
  rw [hy, hu, pow_succ p i, pow_succ p j]
  field_simp
  ring

theorem eigen_reflect (hp : p ≠ 0) (hx : X ≠ 0) (hy : Y = p^(n+1)/X) (i : Fin (n+1)) :
    eigen p Y n i = (p^τ n / X^n) * eigen p X n i.rev := by
  have he : i.val + i.rev.val = n := by rw [Fin.val_rev]; omega
  have hu : (p^(n+1))^i.val * p^τ i.rev.val = p^τ n * p^τ i.val := by
    rw [← pow_mul,← pow_add,τ_reflect he,pow_add]
  have hh : X^n = X^i.val * X^i.rev.val := by rw [← pow_add,he]
  unfold eigen
  rw [hy,div_pow,hh]
  field_simp
  exact hu.trans (mul_comm _ _)

theorem simple_reflect (hp : p ≠ 0) (hx : X ≠ 0) (hy : Y = p^(n+1)/X) (hs : Simple p X n) :
    Simple p Y n := by
  intro i j hij hj he
  rw [d_reflect hp hx hy (show i+(n-i)=n by omega),
    d_reflect hp hx hy (show j+(n-j)=n by omega)] at he
  exact hs (n-j) (n-i) (by omega) (by omega)
    (mul_left_cancel₀ (div_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hx)) he.symm)

theorem transport {A L R S T U V : Square n} {z : ℂ}
    (hl : S*L = L*T) (ha : T*A = z • (A*U)) (hr : U*R = R*V) :
    S * (L*A*R) = z • (L*A*R*V) := by
  rw [← mul_assoc, ← mul_assoc,hl,mul_assoc L T A,ha,Matrix.mul_smul,Matrix.smul_mul]
  simp only [mul_assoc,hr]

theorem antidiagonal (hp : p ≠ 0) (hx : X ≠ 0) (hy : Y = p^(n+1)/X)
    (hs : Simple p X n) {F : Square n}
    (hf : Δ p Y n * F = (p^(n+1)/X^2) • (F * Δ p X n))
    (i j : Fin (n+1)) (hne : i.rev ≠ j) : F i j = 0 := by
  have he : i.val + i.rev.val = n := by rw [Fin.val_rev]; omega
  have h := congrArg (fun T : Square n => T i j) hf
  simp only [Δ,diagonal_mul,Matrix.smul_apply,mul_diagonal,smul_eq_mul] at h
  rw [d_reflect hp hx hy he,mul_assoc] at h
  have h' := mul_left_cancel₀ (div_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hx)) h
  by_contra hbad
  rw [mul_comm (F i j)] at h'
  exact hne (hs.inj _ _ (mul_right_cancel₀ hbad h'))

theorem eigen_transfer (hp : p ≠ 0) (hx : X ≠ 0) (hy : Y = p^(n+1)/X)
    (hs : Simple p X n) {F : Square n}
    (hf : Δ p Y n * F = (p^(n+1)/X^2) • (F * Δ p X n)) :
    diagonal (eigen p Y n) * F = (p^τ n/X^n) • (F * diagonal (eigen p X n)) := by
  apply Matrix.ext
  intro i j
  rw [diagonal_mul,Matrix.smul_apply,mul_diagonal,smul_eq_mul]
  by_cases he : i.rev = j
  · rw [eigen_reflect hp hx hy,he,mul_assoc,mul_comm (F i j)]
  rw [antidiagonal hp hx hy hs hf i j he, mul_zero,zero_mul,mul_zero]

/-- Transfer from the second upper diagonal to all upper diagonals. -/
theorem transfer {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ}
    (hp : Good p) (hx : X ≠ 0) (hy : Y = p^(n+1)/X) (hs : Simple p X n)
    (ha : (D p Y χ n)ᵀ * A = (p^(n+1)/X^2) • (A * (D p X χ n)ᵀ)) :
    (M p Y χ n)ᵀ * A = (p^τ n/X^n) • (A * (M p X χ n)ᵀ) := by
  have hs' := simple_reflect hp.1 hx hy hs
  have hl : Δ p Y n * (C p Y χ n)ᵀ = (C p Y χ n)ᵀ * (D p Y χ n)ᵀ := by
    simpa [Δ] using congrArg Matrix.transpose (D_mul_C χ hs').symm
  have hr : (D p X χ n)ᵀ * (B p X χ n)ᵀ = (B p X χ n)ᵀ * Δ p X n := by
    simpa [Δ] using congrArg Matrix.transpose (B_mul_D χ hs)
  have hf := eigen_transfer hp.1 hx hy hs (transport hl ha hr)
  have hu : (M p Y χ n)ᵀ * (B p Y χ n)ᵀ = (B p Y χ n)ᵀ * diagonal (eigen p Y n) := by
    simpa using congrArg Matrix.transpose (B_mul_M χ hp hs')
  have hv : diagonal (eigen p X n) * (C p X χ n)ᵀ = (C p X χ n)ᵀ * (M p X χ n)ᵀ := by
    simpa using congrArg Matrix.transpose (M_mul_C χ hp hs).symm
  have he := transport hu hf hv
  have hc : (B p Y χ n)ᵀ * ((C p Y χ n)ᵀ * A * (B p X χ n)ᵀ) * (C p X χ n)ᵀ = A := by
    rw [← mul_assoc,← mul_assoc,mul_assoc _ (B p X χ n)ᵀ,← transpose_mul,← transpose_mul,
      C_mul_B χ hs',C_mul_B χ hs,transpose_one,one_mul,mul_one]
  rwa [hc] at he

end RamifiedSiegelSeries.Gunji
