module

public import RamifiedSiegelSeries.GlobalCompareHecke
public import RamifiedSiegelSeries.FrickeOperator

/-!
# Fricke on the real symplectic argument

At the finite place the adjusted translation differs from the Fricke
operator by the left Levi element with diagonal blocks p⁻¹I and pI.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Local Local.PadicModel

variable {n : ℕ} (p : ℕ) [Fact p.Prime]

def frickePair (n : ℕ) : Comparison.Pair n p where
  front := fromBlocks 0 1 (-((p:ℤ) • 1)) 0
  back := fromBlocks 0 (-1) ((p:ℤ) • 1) 0
  fb := by
    conv_rhs => rw [← fromBlocks_one,fromBlocks_smul]
    simp [fromBlocks_multiply]
  bf := by
    conv_rhs => rw [← fromBlocks_one,fromBlocks_smul]
    simp [fromBlocks_multiply]
  front_sim := by simp [J,fromBlocks_multiply,fromBlocks_transpose,fromBlocks_smul]
  back_sim := by simp [J,fromBlocks_multiply,fromBlocks_transpose,fromBlocks_smul]
  pos := (Fact.out : p.Prime).pos

def realFricke (g : Sp n ℝ) := (frickePair p n).real * g

variable {F O : Type*} [Field F] [CommRing O] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}

theorem fricke_translate {u : Fˣ} (hu : (u:F) = p)
    (hm : UnitParameter O χ) (hf : RamifiedSection π 1 χ f) (x : Block n F) :
    (frickePair p n).translate f x = χ (p:F)^n * Local.fricke u f x := by
  have he : (Int.castRingHom F).mapMatrix (frickePair p n).back =
      fromBlocks 0 (-1) ((u:F) • 1) 0 := by
    change (Int.castRingHom F).mapMatrix (fromBlocks 0 (-1) ((p:ℤ) • 1) 0) = _
    rw [hu,RingHom.mapMatrix_apply,fromBlocks_map,Comparison.cast_scale,Int.cast_natCast]
    simp only [← RingHom.mapMatrix_apply,map_zero,map_one,map_neg]
  have hP : fromBlocks ((↑u⁻¹:F) • (1 : Matrix (Fin n) (Fin n) F)) 0 0 ((u:F) • 1) ∈
      symplecticGroup (Fin n) F := by
    simp [SymplecticGroup.fromBlocks_mem_iff,smul_smul]
  have h : Comparison.Pair.adjust p x * (Int.castRingHom F).mapMatrix (frickePair p n).back =
      fromBlocks ((↑u⁻¹:F) • 1) 0 0 ((u:F) • 1) *
        (similitude u x * weyl F (Fin.last n)) := by
    rw [Comparison.Pair.adjust,he,← hu,← fromBlocks_toBlocks x,long_weyl]
    simp [fromBlocks_multiply,similitude_blocks,smul_smul]
  rw [Comparison.Pair.translate,h,hf.2.1 _ _ _ hP,det_smul,det_one,Fintype.card_fin,
    mul_one,hm.map_pow hf.char_one,hu,Local.fricke]

theorem globalize_fricke {u : Fˣ} (hu : (u:F) = p)
    (hm : UnitParameter O χ) (hf : RamifiedSection π 1 χ f) (g : Sp n ℝ)
    {s : ℂ} (hχ : χ (p:F) = (p:ℂ)^(2*s)) :
    globalize f (realFricke p g) s =
      (p:ℂ)^(n*s) * globalize (Local.fricke u f) g s := by
  have hp : (p:F) ≠ 0 := hu ▸ u.ne_zero
  have hc : (p:ℂ)^(n*s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  apply mul_left_cancel₀ hc
  rw [realFricke,← Comparison.Pair.globalize_translate _ hp hm hf g hχ,
    ← mul_assoc,← sq,Complex.cpow_nat_mul,← pow_mul,mul_comm n, pow_mul,
    ← Complex.cpow_ofNat_mul,← hχ]
  unfold globalize weighted finitePart
  simp_rw [fricke_translate p hu hm hf]
  rw [mul_left_comm (χ (p:F)^n),← tsum_mul_left (a := χ (p:F)^n)]
  congr 1
  exact tsum_congr fun _ => mul_assoc _ _ _

theorem levelSeries_fricke {ω : ℚ_[p] → ℂ} (hω : TameQuadratic (p:ℤ_[p]) ω)
    (h2 : p ≠ 2) (hπ : ω (p:ℚ_[p]) = 1) (j : Fin (n+1)) (g : Sp n ℝ) (s : ℂ) :
    levelSeries p ω j.rev (realFricke p g) s =
      (p:ℂ)^(n*s) * ((ω (-1) * ((p:ℂ)^(2*s))⁻¹)^j.val * levelSeries p ω j g s) := by
  have hp := PadicInt.irreducible_p (p := p)
  let z := center n (2*s)
  let χ := centered (p:ℤ_[p]) ω n z
  have ht : TameQuadratic (p:ℤ_[p]) χ := hω.inducing_tame hp (inverseNorm_spec ℚ_[p] hp) _ _
  have hu : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let u := Units.mk0 (p:ℚ_[p]) hu
  have hc : χ (p:ℚ_[p]) = (p:ℂ)^(2*s) := by
    simpa using uniformizer_parameter p ω (by simpa using hπ) n (2*s)
  have he : χ (-(↑u⁻¹:ℚ_[p])) = ω (-1) * ((p:ℂ)^(2*s))⁻¹ := by
    rw [← neg_one_mul,ht.1,show χ (-1) = _ from centered_neg_one hp ω n z]
    congr 1
    apply eq_inv_of_mul_eq_one_left
    rw [← hc,← ht.1,show (p:ℚ_[p]) = ↑u from rfl,Units.inv_mul]
    exact (sectionAt_standard hp hω z j).1.char_one
  unfold levelSeries
  rw [globalize_fricke p (u := u) rfl ht.unitParameter (sectionAt_standard hp hω z j.rev).1 g hc,
    ← he]
  congr 1
  unfold globalize weighted finitePart
  rw [mul_left_comm (χ _ ^ j.val),← tsum_mul_left (a := χ _ ^ j.val)]
  congr 1
  refine tsum_congr fun v => ?_
  rw [fricke_sectionAt hp (two_unit p h2) hω (u := u) (by simp [u]) z j
    (cast_symplectic _ (liftFrame v)),mul_assoc]

end RamifiedSiegelSeries.Spherical
