module

public import RamifiedSiegelSeries.GunjiCount
public import RamifiedSiegelSeries.PolarBound

/-!
# Vanishing of finite Fourier sums in the deficient-rank range

The represented form is an arbitrary diagonal sum of lines, allowing
the coefficients to have positive valuation. The polar bound provides
an explicit cutoff even when the target matrix is singular modulo π.
-/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.ModuleVanish
open Finset Matrix
open scoped Classical
variable {R : Type*} [CommRing R] {n : ℕ} {ι : Type*} [Fintype ι]

private theorem det_rows (w : ι → R) (f : ι → Fin n → R) (hn : Fintype.card ι < n) :
    (∑ i, w i • vecMulVec (f i) (f i)).det = 0 := by
  let L := (detRowAlternating (n := Fin n) (R := R)).toMultilinearMap
  have h : (∑ i, w i • vecMulVec (f i) (f i)) =
      Matrix.of (fun j => ∑ i, (w i * f i j) • f i) := by
    ext j k
    simp [Matrix.sum_apply, vecMulVec_apply, mul_assoc]
  rw [h]
  change L (fun j => ∑ i, (w i * f i j) • f i) = 0
  rw [L.map_sum (α := fun _ => ι) (fun j i => (w i * f i j) • f i)]
  apply sum_eq_zero
  intro a _
  have hna : ¬ Function.Injective a := by
    intro ha
    have hc := Fintype.card_le_of_injective a ha
    rw [Fintype.card_fin] at hc
    exact hn.not_ge hc
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hna
  have he : L (fun j => f (a j)) = 0 :=
    detRowAlternating.map_eq_zero_of_eq _ (congrArg f hij) hne
  rw [L.map_smul_univ (fun j => w (a j) * f (a j) j) (fun j => f (a j)),he,smul_zero]

private def gram (w : ι → R) (f : ι → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, w i • vecMulVec (f i) (f i)

private theorem polar_eq {C D : Matrix (Fin n) (Fin n) R} (h : quad C = quad D) :
    C + Cᵀ = D + Dᵀ := by
  have hd (i : Fin n) : C i i = D i i := by
    simpa only [quad, single_dotProduct, one_mul, mulVec_single_one, Matrix.col_apply]
      using congrFun h (Pi.single i 1)
  ext i j
  have ht := congrFun h (Pi.single i 1 + Pi.single j 1)
  simp only [quad, Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
    one_mul, mulVec_single_one, Matrix.col_apply, hd i, hd j] at ht
  simp only [Matrix.add_apply, transpose_apply]
  linear_combination ht

private theorem gram_ne {p : R} {h : ℕ} {C : Matrix (Fin n) (Fin n) R}
    (hb : PolarBound p h C) (hp : p^(h*n) ≠ 0) (w : ι → R)
    (f : ι → Fin n → R) (hn : Fintype.card ι < n) :
    quad (gram w f) ≠ quad C := by
  intro he
  have ha : (gram w f + (gram w f)ᵀ) = ∑ i, (w i + w i) • vecMulVec (f i) (f i) := by
    ext i j
    simp only [gram,Matrix.add_apply,transpose_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,vecMulVec_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro _ _
    ring
  obtain ⟨X,hX⟩ := PolarBound.iff_matrix.mp hb
  apply hp
  have H := congrArg Matrix.det hX
  rw [← polar_eq he,ha,det_mul,det_rows _ _ hn,zero_mul,det_smul,det_one,
    mul_one,Fintype.card_fin,← pow_mul] at H
  exact H.symm

private theorem pair_gram (w : ι → R) (f : ι → Fin n → R) (S : Matrix (Fin n) (Fin n) R) :
    pair (gram w f) S = ∑ i, w i * quad S (f i) := by
  simp only [gram,quad,← pair_tensor,pair,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem char_sum (φ : AddChar R ℂ) (g : ι → R) :
    φ (∑ i, g i) = ∏ i, φ (g i) := by
  suffices ∀ s : Finset ι, φ (∑ i ∈ s, g i) = ∏ i ∈ s, φ (g i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

variable [Fintype R]

private theorem gram_fourier (φ : AddChar R ℂ) (w : ι → R) (S : Sym n R) :
    (∑ f : ι → Fin n → R, φ (pair (gram w f) S.val)) =
      ((Fintype.card R : ℂ)^n)^Fintype.card ι * ∏ i, formMean φ S (w i) := by
  have hn : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (d : R) : (∑ u : Fin n → R, φ (d * quad S.val u)) =
      (Fintype.card R : ℂ)^n * formMean φ S d :=
    (mul_div_cancel₀ _ (pow_ne_zero _ hn)).symm
  simp only [pair_gram,char_sum]
  rw [← Fintype.prod_sum (fun i : ι => fun u : Fin n → R =>
    φ (w i * quad S.val u))]
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ]

theorem orthogonal_zero [DecidableEq R] {φ : AddChar R ℂ} (hφ : Primitive φ)
    {p : R} {h : ℕ} {C : Matrix (Fin n) (Fin n) R} (hb : PolarBound p h C)
    (hp : p^(h*n) ≠ 0) (w : ι → R) (hn : Fintype.card ι < n) :
    weightedSum φ C (fun S => ∏ i, formMean φ S (w i)) = 0 := by
  have hc : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card ι) (pow_ne_zero n hc))
  rw [mul_zero]
  trans ∑ f : ι → Fin n → R, ∑ S : Sym n R, φ (pair (gram w f) S.val + -pair C S.val)
  · rw [sum_comm,weightedSum,Finset.mul_sum]
    refine sum_congr rfl fun S _ => ?_
    simp only [AddChar.map_add_eq_mul, ← Finset.sum_mul]
    rw [gram_fourier,mul_assoc]
  · apply sum_eq_zero
    intro f _
    rw [symmetric_orthogonality hφ,ite_eq_right (gram_ne hb hp w f hn)]

/-- A distinguished binary form and two sets of hyperbolic planes. -/
def weight (φ : AddChar R ℂ) (p u v : R) (a b : ℕ) (S : Sym n R) : ℂ :=
  formMean φ S u * formMean φ S (p*v) *
    ((formMean φ S p * formMean φ S (-p))^a * (formMean φ S 1 * formMean φ S (-1))^b)

theorem weight_zero [DecidableEq R] {φ : AddChar R ℂ} (hφ : Primitive φ)
    {p : R} {h : ℕ} {C : Matrix (Fin n) (Fin n) R} (hb : PolarBound p h C)
    (hp : p^(h*n) ≠ 0) (u v : R) {a b : ℕ} (hn : 2*(a+b+1) < n) :
    weightedSum φ C (weight φ p u v a b) = 0 := by
  let w : Bool ⊕ (Fin a × Bool) ⊕ (Fin b × Bool) → R :=
    Sum.elim (fun i => if i then u else p*v)
      (Sum.elim (fun i => if i.2 then p else -p) (fun i => if i.2 then 1 else -1))
  have hd : Fintype.card (Bool ⊕ (Fin a × Bool) ⊕ (Fin b × Bool)) < n := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  convert orthogonal_zero hφ hb hp w hd using 2
  funext S
  simp [Fintype.prod_sum_type,Fintype.prod_prod_type,w,weight]

end RamifiedSiegelSeries.Local.ModuleVanish
