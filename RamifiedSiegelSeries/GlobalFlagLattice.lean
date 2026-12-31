module

public import RamifiedSiegelSeries.GlobalCuspSeries
public import RamifiedSiegelSeries.GlobalMellinStrip

/-! # Integral vectors in a moving symplectic frame -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag
open Matrix

abbrev Ix (n : ℕ) := Fin n ⊕ Fin n
variable {n : ℕ} (g : Sp n ℝ) (δ : Sp n ℤ)

theorem sp_unit {R : Type*} [CommRing R] (a : Sp n R) : IsUnit a.val :=
  ⟨⟨a.val,(a⁻¹).val,congrArg Subtype.val (mul_inv_cancel a),
      congrArg Subtype.val (inv_mul_cancel a)⟩,rfl⟩

def translated (u : Ix n → ℤ) : Ix n → ℝ := (fun i => (u i:ℝ)) ᵥ* g.val

def lengthSq (u : Ix n → ℤ) := translated g u ⬝ᵥ translated g u

theorem translated_injective : Function.Injective (translated g) := by
  intro u v h
  have hh := vecMul_injective_of_isUnit (sp_unit g) h
  exact funext fun i => Int.cast_injective (congrFun hh i)

@[simp] theorem translated_zero : translated g 0 = 0 := by ext; simp [translated,vecMul,dotProduct]

theorem lengthSq_nonneg (u : Ix n → ℤ) : 0 ≤ lengthSq g u :=
  by unfold lengthSq dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem norm_le_lengthSq (u : Ix n → ℤ) : ‖translated g u‖^2 ≤ lengthSq g u := by
  rw [← Real.le_sqrt (norm_nonneg _) (lengthSq_nonneg _ _),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  refine Real.le_sqrt_of_sq_le ?_
  rw [Real.norm_eq_abs,sq_abs,sq]
  exact Finset.single_le_sum (f := fun j => translated g u j * translated g u j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

set_option maxHeartbeats 800000 in
theorem summable_lengths {m : ℝ} (hm : (n:ℝ) < m) :
    Summable (fun u => lengthSq g u ^ (-m)) := by
  let e := Matrix.toLinearEquiv' g.valᵀ ((isUnit_transpose _).mpr (sp_unit g)).invertible
  let b := (Pi.basisFun ℝ (Ix n)).map e
  let L := Submodule.span ℤ (Set.range b)
  let f : (Ix n → ℤ) → L := fun v => ⟨translated g v,by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    have he : translated g v = e (fun j => (v j : ℝ)) :=
      (mulVec_transpose _ _).symm
    rw [he,Module.Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
      Pi.basisFun_repr]
    exact ⟨v i,rfl⟩⟩
  have hi : Function.Injective f := fun _ _ h =>
    translated_injective g (congrArg Subtype.val h)
  have hr : (2:ℕ)*(-m) < -(Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L,Module.finrank_fintype_fun_eq_card,Fintype.card_sum,
      Fintype.card_fin]
    push_cast
    linarith
  have hs : Summable (fun v => ‖translated g v‖^((2:ℕ)*(-m))) := by
    simpa only [Function.comp_def,Submodule.norm_coe,f] using!
      (ZLattice.summable_norm_rpow L _ hr).comp_injective hi
  apply hs.of_nonneg_of_le (fun v => Real.rpow_nonneg (lengthSq_nonneg g v) _)
  intro v
  rw [Real.rpow_natCast_mul (norm_nonneg _)]
  by_cases hv : translated g v = 0
  · simp [lengthSq,hv]
  exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (norm_pos_iff.mpr hv))
    (norm_le_lengthSq g v) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

def embed (v : Fin n → ℤ) := Sum.elim (0 : Fin n → ℤ) v ᵥ* δ.val

theorem embed_injective : Function.Injective (embed δ) := by
  intro u v h
  exact funext fun i => congrFun (vecMul_injective_of_isUnit (sp_unit δ) h) (.inr i)

theorem translated_embed (v : Fin n → ℤ) :
    translated g (embed δ v) = (fun i => (v i:ℝ)) ᵥ* lower δ g := by
  have h : (fun i => (embed δ v i:ℝ)) =
      Sum.elim (0 : Fin n → ℝ) (fun i => (v i:ℝ)) ᵥ* (realSp δ).val := by
    ext j
    simp [embed,vecMul,dotProduct,Fintype.sum_sum_type,realSp]
  rw [translated,h,vecMul_vecMul]
  ext j
  simp [vecMul,dotProduct,Fintype.sum_sum_type,lower]

def gram := lower δ g * (lower δ g)ᵀ

theorem gram_eval (v : Fin n → ℤ) :
    lengthSq g (embed δ v) =
      (fun i => (v i:ℝ)) ⬝ᵥ gram g δ *ᵥ (fun i => (v i:ℝ)) := by
  rw [lengthSq,translated_embed,gram,← mulVec_mulVec,mulVec_transpose,dotProduct_mulVec]

end RamifiedSiegelSeries.Spherical.Flag
