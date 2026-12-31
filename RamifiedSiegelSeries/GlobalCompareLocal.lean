module

public import RamifiedSiegelSeries.GlobalCompareHeight

/-!
# Comparing the two translations term by term

The inverse similitude is used at the finite place. Removing the
multiplier on the left does not affect the lower blocks.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Comparison
open Matrix

variable {n : ℕ}

open Local

namespace Pair

variable {p : ℕ} (a : Pair n p) {F : Type*} [Field F]

def adjust (p : ℕ) (x : Mat n F) : Mat n F :=
  fromBlocks ((p:F)⁻¹ • 1) 0 0 1 * x

def translate (f : Mat n F → ℂ) (x : Mat n F) :=
  f (adjust p x * (Int.castRingHom F).mapMatrix a.back)

theorem rows_adjust (p : ℕ) (x : Mat n F) : rows (adjust p x) = rows x := by
  have he : rows (fromBlocks ((p:F)⁻¹ • 1) 0 0 1 : Mat n F) = rows 1 := by
    rw [← fromBlocks_one]
    rfl
  rw [adjust,rows_mul,he,← rows_mul,Matrix.one_mul]

theorem adjust_mem (hp : (p:F) ≠ 0) {x : Mat n F} (hx : x ∈ Sp n F) :
    adjust p x * (Int.castRingHom F).mapMatrix a.back ∈ Sp n F := by
  let P : Mat n F := fromBlocks ((p:F)⁻¹ • 1) 0 0 1
  have hP : P * J _ F * Pᵀ = (p:F)⁻¹ • J _ F := by
    simp [P,J,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_smul]
  apply SymplecticGroup.mem_iff.mpr
  change P*x*_ * _ * (P*x*(Int.castRingHom F).mapMatrix a.back)ᵀ = _
  rw [transpose_mul,transpose_mul,Matrix.mul_assoc (P*x),← Matrix.mul_assoc,
    Matrix.mul_assoc (P*x) (_ * J _ _),cast_sim F a.back_sim,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_assoc P,← Matrix.mul_assoc,Matrix.mul_assoc P (x * _),
    SymplecticGroup.mem_iff.mp hx,hP,smul_inv_smul₀ hp]

theorem local_rows (γ δ : Sp n ℤ) {E : Sq n}
    (hE : rows δ.val * a.back = E * rows γ.val) :
    rows (adjust p ((Int.castRingHom F).mapMatrix δ.val) *
      (Int.castRingHom F).mapMatrix a.back * (Int.castRingHom F).mapMatrix (γ⁻¹).val) =
      (Int.castRingHom F).mapMatrix E * rows (1 : Mat n F) := by
  have hi : γ.val * (γ⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have hm := congrArg (fun M => M.map (Int.castRingHom F)) hE
  rw [Matrix.map_mul,Matrix.map_mul] at hm
  change rows ((Int.castRingHom F).mapMatrix δ.val) * (Int.castRingHom F).mapMatrix a.back =
    (Int.castRingHom F).mapMatrix E * rows ((Int.castRingHom F).mapMatrix γ.val) at hm
  rw [rows_mul,rows_mul,rows_adjust,hm,Matrix.mul_assoc,← rows_mul,← map_mul,hi,map_one]

theorem rows_parabolic {A : Mat n F} {E : Matrix (Fin n) (Fin n) F}
    (h : rows A = E * rows (1 : Mat n F)) :
    A = fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ 0 E := by
  have hc : A.toBlocks₂₁ = 0 := by
    ext i j
    have he := congrArg (fun M => M i (Sum.inl j)) h
    simpa [rows,Matrix.mul_apply,Matrix.one_apply,Matrix.toBlocks₂₁] using he
  have hd : A.toBlocks₂₂ = E := by
    ext i j
    have he := congrArg (fun M => M i (Sum.inr j)) h
    simpa [rows,Matrix.mul_apply,Matrix.one_apply,Matrix.toBlocks₂₂] using he
  rw [← hd,← hc,fromBlocks_toBlocks]

variable {O : Type*} [CommRing O] [Algebra O F]
    {π : O} {χ : F → ℂ} {c : ℕ} {f : Mat n F → ℂ}

theorem finite_translate (hp : (p:F) ≠ 0) (hf : RamifiedSection π c χ f)
    (v w : oriented n) {E : Sq n}
    (hE : rows (liftFrame w).val * a.back = E * rows (liftFrame v).val) :
    finitePart (a.translate f) w = χ (E.det:F) * finitePart f v := by
  let γ := liftFrame v
  let δ := liftFrame w
  let Y := adjust p ((Int.castRingHom F).mapMatrix δ.val) * (Int.castRingHom F).mapMatrix a.back
  let A := Y * (Int.castRingHom F).mapMatrix (γ⁻¹).val
  have ha : A ∈ Sp n F := mul_mem (a.adjust_mem hp (cast_symplectic F δ)) (cast_symplectic F γ⁻¹)
  have he : A = fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ 0 ((Int.castRingHom F).mapMatrix E) :=
    rows_parabolic (a.local_rows γ δ hE)
  have hi : (γ⁻¹).val * γ.val = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hy : Y = A * (Int.castRingHom F).mapMatrix γ.val := by
    unfold A
    rw [Matrix.mul_assoc,← map_mul,hi,map_one,Matrix.mul_one]
  change f Y = χ (E.det:F) * f ((Int.castRingHom F).mapMatrix γ.val)
  rw [he] at ha
  rw [hy,he,hf.2.1 _ _ _ ha,← RingHom.map_det]
  rfl

theorem det_prime_power [Fact p.Prime] {D E : Sq n}
    (he : 0 < E.det) (hd : D.det * E.det = (p:ℤ)^n) :
    ∃ r ≤ n, E.det = (p:ℤ)^r := by
  have hdiv : E.det ∣ (p:ℤ)^n := ⟨D.det,by rw [mul_comm,hd]⟩
  have h := Int.natAbs_dvd_natAbs.mpr hdiv
  rw [Int.natAbs_pow,Int.natAbs_natCast] at h
  obtain ⟨r,hr,he'⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp h
  exact ⟨r,hr,by rw [← Int.natAbs_of_nonneg he.le,he',Nat.cast_pow]⟩

variable [Fact p.Prime] (hp : (p:F) ≠ 0) (hm : UnitParameter O χ)
    (hf : RamifiedSection π c χ f) (g : Sp n ℝ) {s : ℂ} (hχ : χ (p:F) = (p:ℂ)^(2*s))

include hp hm hf hχ

theorem term (v : oriented n) :
    finitePart (a.translate f) (a.perm v) * summand (metric g) s (a.perm v).val =
      (p:ℂ)^(n*s) * (finitePart f v * summand (metric (a.real*g)) s v.val) := by
  obtain ⟨D,hd,hD⟩ := a.perm_step v
  obtain ⟨E,he,hde,hE⟩ := a.reverse v (a.perm v) hd hD
  obtain ⟨r,_,hr⟩ := det_prime_power he hde
  have h1 : χ 1 = 1 := by simpa using hf.1 1 (by simp)
  rw [a.finite_translate hp hf v (a.perm v) hE,hr,Int.cast_pow,Int.cast_natCast,
    hm.map_pow h1,hχ,mul_comm _ (finitePart f v),mul_assoc,
    ← a.scale_summand v (a.perm v) g s hE hr,mul_left_comm]

theorem globalize_translate :
    globalize (a.translate f) g s = (p:ℂ)^(n*s) * globalize f (a.real*g) s := by
  unfold globalize weighted
  rw [← a.perm.tsum_eq (fun v => finitePart (a.translate f) v * summand (metric g) s v.val),
    mul_left_comm ((p:ℂ)^(n*s)),← tsum_mul_left (a := (p:ℂ)^(n*s))]
  congr 1
  exact tsum_congr (a.term hp hm hf g hχ)

theorem summable_translate
    (hs : Summable (fun v : oriented n => finitePart f v * summand (metric (a.real*g)) s v.val)) :
    Summable (fun v : oriented n => finitePart (a.translate f) v * summand (metric g) s v.val) := by
  apply a.perm.summable_iff.mp
  exact (hs.mul_left ((p:ℂ)^(n*s))).congr fun v => (a.term hp hm hf g hχ v).symm

end Pair

end RamifiedSiegelSeries.Spherical.Comparison
