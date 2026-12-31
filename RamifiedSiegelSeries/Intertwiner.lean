module

public import RamifiedSiegelSeries.Complex
public import RamifiedSiegelSeries.ComplexKernel

/-!
# Entrywise form and the finite functional equation

The raw expression is only used at parameters where its denominators
are regular. The action of the continued matrix can instead be read
directly from the polynomial eigenvalues.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries
open Finset Matrix

/-- Entry of the balanced ₄φ₃ formula in the original normalization.
Input indices i and j correspond to 2i and 2j in degree 2N. -/
def fourPhiThree (q : ℝ) (u β : ℂ) (N i j : ℕ) : ℂ :=
  let b : ℂ := base q
  let a : ℂ := grid q N
  let x : ℂ := grid q i
  let y : ℂ := grid q j
  β^(2*N+2*i-2*j) * cEvenScalar q u N * b^(i*j+j) *
    (cPoch b (u*y) i / cPoch b (a/q) i) *
    (cPoch b a j * cPoch b (u*x) j / (cPoch b (1/q) j * cPoch b b j)) *
    ∑ k ∈ range (min i j+1),
      b^k * cPoch b (u*q*a) k * cPoch b (u*q) k * cPoch b x k * cPoch b y k /
        (cPoch b a k * cPoch b b k * (cPoch b (u*x) k * cPoch b (u*y) k))

theorem odd_poch_ne {q : ℝ} (hq : 1 < q) (N i : ℕ) :
    poch (base q) (grid q N/q) i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro k _
  rw [Kernel.base_pow, ← div_eq_mul_inv]
  exact sub_ne_zero.mpr fun he => Kernel.odd_gap hq N k
    (sub_eq_zero.mpr (by simpa using (eq_div_iff (Kernel.grid_pos hq k).ne').mp he))

private theorem assemble {d : ℂ} (hd : d ≠ 0)
    (B c e f g a p t x z r s : ℂ) :
    B*c*(e/f*(g*a*d/p*(t*(x*z)/(r*d)*s))) =
      B*e/f*c*(t*g)*(x/r)*(a*z/p)*s := by
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = (d*d⁻¹)*(B*e*f⁻¹*c*(t*g)*(x*r⁻¹)*(a*z*p⁻¹)*s) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hd, one_mul]

theorem M_entry {q : ℝ} (hq : 1 < q) {β : ℂ} (hβ : β ≠ 0) (u : ℂ) {N : ℕ}
    (i j : Fin (N+1))
    (hu : ∀ r s : ℕ, (r = i.val ∨ r = j.val) → s < min i.val j.val →
      u * (grid q r : ℂ) ≠ grid q s) :
    M q u β N i j = fourPhiThree q u β N i j := by
  have hβpow : β^(2*N+2*i.val-2*j.val) = β^(2*N)*β^(2*i.val)/β^(2*j.val) := by
    rw [eq_div_iff (pow_ne_zero _ hβ), ← pow_add, Nat.sub_add_cancel (by omega), pow_add]
  have hd : cPoch (base q) ((grid q N : ℂ)/q) j.val ≠ 0 := by
    rw [← Complex.ofReal_div, ← ofReal_poch]
    exact Complex.ofReal_ne_zero.mpr (odd_poch_ne hq N j)
  have he : specialize u (kernelPoly q N i j) = cG q u N i j :=
    cKernelPoly_eval_entry q u N i j hq hu (by omega)
  simp only [M, Matrix.smul_apply, smul_eq_mul, block, of_apply, entry, map_mul, specialize_C, he]
  unfold weight fourPhiThree cG
  simp only [hβpow, pow_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    ofReal_poch, Complex.ofReal_one]
  exact assemble hd _ _ _ _ _ _ _ _ _ _ _ _

/-- Direct finite-sum statement for every original column on the regular locus. -/
theorem fourPhiThree_eigen {q : ℝ} (hq : 1 < q) {u β : ℂ} (hβ : β ≠ 0) (hu : u ≠ 0)
    {N m : ℕ} (hm : m ≤ 2*N) (i : Fin (N+1))
    (hreg : ∀ r s : ℕ, s < r → r ≤ N → u * (grid q r : ℂ) ≠ grid q s)
    (hden : cPoch ((q:ℂ)^2) (q/((q:ℂ)^(2*N)*u)) m ≠ 0) :
    ∑ j : Fin (N+1), fourPhiThree q u β N i j * cEvenCol q β N m j =
      β^(2*N) * cLambdaZero q u N * cLambdaRatio q u N m * cEvenCol q β N m i := by
  have he := congrFun (M_eigen hq hβ hu hm hden) i
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro j _
  exact congrArg (· * cEvenCol q β N m j) (M_entry hq hβ u i j
    (fun r s hr hs => hreg r s (by omega) (by omega))).symm

/-- Composition under u ↦ u⁻¹ is scalar. No spectral factor is canceled. -/
theorem M_inversion {q : ℝ} (hq : 1 < q) {β u : ℂ} (hβ : β ≠ 0) (hu : u ≠ 0)
    (N : ℕ) :
    M q u β N * M q u⁻¹ β N =
      ((β^(2*N) * cLambdaZero q u N) * (β^(2*N) * cLambdaZero q u⁻¹ N)) • (1 : Square N) := by
  have he (v : ℂ) (hv : v ≠ 0) :
      cEvenScalar q v N * cSpectral q v N 0 = cLambdaZero q v N := by
    apply Normalization.evenScalar_spectral_zero _ _ hv
    · exact Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
    intro k
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
    exact (one_lt_pow₀ hq (Nat.succ_ne_zero (2*k))).ne'
  rw [M, M, smul_mul_assoc, mul_smul_comm, block_inversion hq hβ hu, smul_smul, smul_smul,
    ← he u hu, ← he u⁻¹ (inv_ne_zero hu)]
  congr 1
  ring

end RamifiedSiegelSeries
