module

public import RamifiedSiegelSeries.GunjiWalk
public import RamifiedSiegelSeries.RawMatrix

/-! # Bandedness in the q-Krawtchouk coordinates -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Gunji
open Matrix Finset

variable {n : ℕ} {q : ℝ} {X χ β u : ℂ}

def functional (q : ℝ) (β : ℂ) (i : Fin (n+1)) : CRow n :=
  { toFun := fun v ↦ ((fullK q β n)⁻¹ *ᵥ gauge β v) i
    map_add' := by
      intro v z
      have h : gauge β (v+z) = gauge β v + gauge β z := by funext; simp [gauge,mul_add]
      rw [h,mulVec_add,Pi.add_apply]
    map_smul' := by
      intro b v
      have h : gauge β (b • v) = b • gauge β v := by funext; simp [gauge,mul_left_comm]
      rw [h,mulVec_smul,Pi.smul_apply]; rfl }

def col (q : ℝ) (j : Fin (n+1)) := cFullCol q 1 n j

theorem functional_apply (v : CVec n) (i : Fin (n+1)) :
    functional q β i v = ((fullK q β n)⁻¹ *ᵥ gauge β v) i := by
  simp [functional]

theorem gauge_col (β : ℂ) (j : Fin (n+1)) : gauge β (col q j) = (fullK q β n).col j := by
  ext; simp [gauge,col,fullK,cFullCol]

theorem functional_col (hq : 1 < q) (hb : β ≠ 0) (i j : Fin (n+1)) :
    functional q β i (col q j) = if i = j then 1 else 0 := by
  rw [functional_apply,gauge_col]
  change ((fullK q β n)⁻¹ * fullK q β n) i j = _
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (fullK_isUnit hq hb n)
  simp [nonsing_inv_mul _ h, Matrix.one_apply]

theorem functional_walk (hq : 1 < q) (hb : β ≠ 0) (i : Fin (n+1)) (v : CVec n) :
    functional q β i (cT q n v) = θ q n i * functional q β i v := by
  have hspan : Submodule.span ℂ (Set.range (col (n := n) q)) = ⊤ := by
    apply (cFullCol_independent hq (one_ne_zero : (1:ℂ) ≠ 0) n).span_eq_top_of_card_eq_finrank
    simp
  have hv : v ∈ Submodule.span ℂ (Set.range (col (n := n) q)) := hspan ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    have he : cT q n (col q j) = θ q n j • col q j := cT_fullCol hq (by omega)
    rw [he,map_smul,smul_eq_mul,functional_col hq hb]; split <;> simp_all
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,mul_add]
  | smul a x _ hx => rw [map_smul,map_smul,hx,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]

def coord (q : ℝ) (β : ℂ) (i j : Fin (n+1)) := functional q β i (Z q (col q j))
def back (q : ℝ) (β : ℂ) (i j : Fin (n+1)) := functional q β i (lag q (col q j))

theorem coord_rel (hq : 1 < q) (hb : β ≠ 0) (i j : Fin (n+1)) :
    (q:ℂ) * θ q n i * coord q β i j =
      θ q n j * coord q β i j + ((q:ℂ)^2-1) * back q β i j := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have he : cT q n (col q j) = θ q n j • col q j := cT_fullCol hq (by omega)
  have h := functional_walk hq hb i (col q j |> Z q)
  rw [cT_Z hq0 he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  unfold coord back
  rw [mul_assoc,← h]
  field_simp

theorem back_rel (hq : 1 < q) (hb : β ≠ 0) (i j : Fin (n+1)) :
    (q:ℂ) * θ q n i * back q β i j =
      (q:ℂ)^2 * θ q n j * back q β i j + ((q:ℂ)^2-1) * (q:ℂ)^n * coord q β i j -
        ((q:ℂ)-1)*((q:ℂ)^(n+1)+1) * (if i = j then 1 else 0) := by
  have hq0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have he : cT q n (col q j) = θ q n j • col q j := cT_fullCol hq (by omega)
  have h := functional_walk hq hb i (lag q (col q j))
  rw [cT_lag hq0 he,map_sub,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,functional_col hq hb] at h
  unfold coord back
  rw [mul_assoc,← h,pow_succ _ n]
  field_simp

end RamifiedSiegelSeries.Gunji
