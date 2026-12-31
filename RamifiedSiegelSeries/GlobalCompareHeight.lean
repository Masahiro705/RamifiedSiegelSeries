module

public import RamifiedSiegelSeries.GlobalCompareMove

/-! # The change of the real metric under a rational similitude -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Comparison
open Matrix

variable {n : ℕ}


theorem cast_scale {I K : Type*} (F : Type*) [CommRing F] (r : ℤ) (M : Matrix I K ℤ) :
    (r • M).map (Int.castRingHom F) = (r : F) • M.map (Int.castRingHom F) := by
  ext i j
  simp

theorem cast_sim (F : Type*) [CommRing F] {p : ℕ} {a : Mat n ℤ}
    (h : a * J _ ℤ * aᵀ = (p:ℤ) • J _ ℤ) :
    (Int.castRingHom F).mapMatrix a * J _ F * ((Int.castRingHom F).mapMatrix a)ᵀ =
      (p:F) • J _ F := by
  have he := congrArg (fun M => M.map (Int.castRingHom F)) h
  rw [Matrix.map_mul,Matrix.map_mul,transpose_map,map_J,cast_scale,map_J,Int.cast_natCast] at he
  exact he

namespace Pair

variable {p : ℕ} (a : Pair n p)

def real : Sp n ℝ :=
  ⟨(Real.sqrt p)⁻¹ • (Int.castRingHom ℝ).mapMatrix a.front,by
    have hp : 0 < (p:ℝ) := by exact_mod_cast a.pos
    apply SymplecticGroup.mem_iff.mpr
    rw [transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      cast_sim ℝ a.front_sim,smul_smul,← sq,inv_pow,Real.sq_sqrt hp.le,
      inv_smul_smul₀ hp.ne']⟩

theorem real_rows (γ δ : Sp n ℤ) (g : Sp n ℝ) {E : Sq n}
    (hE : rows δ.val * a.back = E * rows γ.val) :
    (Int.castRingHom ℝ).mapMatrix E * lower γ (a.real * g) =
      Real.sqrt p • lower δ g := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast a.pos
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have h : E * (rows γ.val * a.front) = (p:ℤ) • rows δ.val := by
    rw [← Matrix.mul_assoc,← hE,Matrix.mul_assoc,a.bf,Matrix.mul_smul,Matrix.mul_one]
  have hm := congrArg (fun M => M.map (Int.castRingHom ℝ)) h
  rw [Matrix.map_mul,Matrix.map_mul,cast_scale,Int.cast_natCast] at hm
  change (Int.castRingHom ℝ).mapMatrix E *
    (rows (realSp γ).val * (Int.castRingHom ℝ).mapMatrix a.front) =
      (p:ℝ) • rows (realSp δ).val at hm
  change (Int.castRingHom ℝ).mapMatrix E *
      rows ((realSp γ).val * (((Real.sqrt p)⁻¹ • (Int.castRingHom ℝ).mapMatrix a.front) * g.val)) =
    Real.sqrt p • rows ((realSp δ).val * g.val)
  rw [rows_mul,rows_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc
    (rows (realSp γ).val),← Matrix.mul_assoc,hm,Matrix.smul_mul,smul_smul,
    show (Real.sqrt p)⁻¹ * (p:ℝ) = Real.sqrt p from by
      conv_lhs => rhs; rw [← Real.sq_sqrt hp.le,sq]
      rw [inv_mul_cancel_left₀ hs.ne']]

theorem real_height (v w : oriented n) (g : Sp n ℝ) {E : Sq n}
    (hE : rows (liftFrame w).val * a.back = E * rows (liftFrame v).val) :
    (E.det:ℝ)^2 * height (metric (a.real * g)) v.val = (p:ℝ)^n * height (metric g) w.val := by
  let γ := liftFrame v
  let δ := liftFrame w
  have he := a.real_rows γ δ g hE
  have hm := congrArg (fun M => (M * Mᵀ).det) he
  rw [transpose_mul,transpose_smul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (lower γ _),det_mul,det_mul,det_transpose,← RingHom.map_det,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,Real.sq_sqrt (Nat.cast_nonneg _),
    det_smul,Fintype.card_fin] at hm
  rw [← liftFrame_spec v,← liftFrame_spec w,metric_height,metric_height,← mul_assoc,
    mul_comm _ (n.factorial:ℝ),mul_assoc,← mul_assoc ((p:ℝ)^n),mul_comm _ (n.factorial:ℝ),
    mul_assoc,← hm]
  change (n.factorial:ℝ) * ((E.det:ℝ)^2 * (lower γ _ * (lower γ _)ᵀ).det) =
    (n.factorial:ℝ) * (((E.det:ℝ) * _) * E.det)
  ring

theorem scale_summand (v w : oriented n) (g : Sp n ℝ) (s : ℂ) {E : Sq n}
    (hE : rows (liftFrame w).val * a.back = E * rows (liftFrame v).val)
    {r : ℕ} (hr : E.det = (p:ℤ)^r) :
    (p:ℂ)^(n*s) * summand (metric (a.real * g)) s v.val =
      ((p:ℂ)^(2*s))^r * summand (metric g) s w.val := by
  have hm := a.real_height v w g hE
  rw [hr,Int.cast_pow,Int.cast_natCast,← pow_mul] at hm
  have he := congrArg (fun x : ℝ => (x:ℂ)^s) hm
  simp only [Complex.ofReal_mul,Complex.ofReal_mul_cpow (pow_nonneg (Nat.cast_nonneg p) _)] at he
  simp only [Complex.ofReal_pow,Complex.ofReal_natCast,← Complex.natCast_cpow_natCast_mul] at he
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,Complex.cpow_nat_mul] at he
  have hv : 0 < height (metric (a.real*g)) v.val := by
    rw [← liftFrame_spec v]
    exact height_pos (metric_pos _) (plucker_ne_zero _)
  have hw : 0 < height (metric g) w.val := by
    rw [← liftFrame_spec w]
    exact height_pos (metric_pos _) (plucker_ne_zero _)
  unfold summand
  rw [Complex.cpow_neg,Complex.cpow_neg,← div_eq_mul_inv,← div_eq_mul_inv,
    div_eq_div_iff (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hv.ne')))
      (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hw.ne')))]
  exact he.symm

end Pair

end RamifiedSiegelSeries.Spherical.Comparison
