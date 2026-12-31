module

public import RamifiedSiegelSeries.WeylSimilitude
public import RamifiedSiegelSeries.WeylLaurent

/-! # The action of integral unit similitudes on the standard sections -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {n : ℕ} {j : Fin (n+1)} {χ : F → ℂ} {f : Block n F → ℂ}

theorem RamifiedSection.similitude_weyl (hf : RamifiedSection π 1 χ f)
    (hχ : TameQuadratic π χ) (u : Oˣ) (i : Fin (n+1)) (g : Block n F) :
    f (g * (similitude u (weyl O i)).map (algebraMap O F)) =
      χ (algebraMap O F (u:O))^i.val * f (g * (weyl O i).map (algebraMap O F)) := by
  rw [Local.similitude_weyl, Matrix.map_mul, ← Matrix.mul_assoc,
    hf.2.2 _ _ _ _ (partialUnit_mem u i) (by simp), partialUnit_det, map_pow, hχ.map_pow]

theorem StandardSection.similitude_of_ne (hf : StandardSection π χ j f)
    (hχ : TameQuadratic π χ) (u : Oˣ) {g : Block n F} (hg : f g ≠ 0) :
    f (similitude (Units.map (algebraMap O F).toMonoidHom u) g) =
      χ (algebraMap O F (u:O))^j.val * f g := by
  obtain ⟨A,B,D,a,b,c,d,hP,hK,hc,_,rfl⟩ := hf.2.2 g hg
  have hP' := similitude_mem (Units.map (algebraMap O F).toMonoidHom u) hP
  rw [similitude_blocks, smul_zero] at hP'
  have hK' := similitude_mem u hK
  rw [similitude_blocks] at hK'
  have hc' (i j : Fin n) : π^1 ∣ ((↑u⁻¹:O) • c) i j := by
    rw [pow_one, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_right (hc i j) _
  rw [similitude_mul, similitude_mul, similitude_blocks, smul_zero, similitude_map,
    similitude_map, similitude_blocks, hf.1.2.2 _ _ _ _ hK' hc',
    hf.1.2.2 _ _ _ _ hK (fun i j => by simpa using hc i j), hf.1.similitude_weyl hχ,
    hf.1.2.1 _ _ _ hP', hf.1.2.1 _ _ _ hP]
  exact mul_left_comm _ _ _

theorem StandardSection.similitude_apply (hf : StandardSection π χ j f)
    (hχ : TameQuadratic π χ) (u : Oˣ) (g : Block n F) :
    f (similitude (Units.map (algebraMap O F).toMonoidHom u) g) =
      χ (algebraMap O F (u:O))^j.val * f g := by
  by_cases h : f g ≠ 0
  · exact hf.similitude_of_ne hχ u h
  rw [not_ne_iff.mp h, mul_zero]
  by_contra h'
  have H := hf.similitude_of_ne hχ u⁻¹ h'
  rw [map_inv, similitude_inv, not_ne_iff.mp h] at H
  exact (mul_ne_zero (pow_ne_zero _ (hχ.nonzero (u⁻¹.isUnit.map (algebraMap O F)).ne_zero)) h') H.symm

theorem RamifiedSection.similitude_bigCell (hf : RamifiedSection π 1 χ f)
    (hχ : TameQuadratic π χ) (u : Oˣ) (X : Sym n F) (g : Block n F) :
    f (bigCell ⟨algebraMap O F (u:O) • X.val, X.property.smul _⟩ * g) =
      χ (algebraMap O F (u:O))^n *
        f (similitude (Units.map (algebraMap O F).toMonoidHom u) (bigCell X) * g) := by
  let v := Units.map (algebraMap O F).toMonoidHom u
  have hP : fromBlocks ((↑v⁻¹:F) • (1 : Matrix (Fin n) (Fin n) F)) 0 0 ((v:F) • 1) ∈
      symplecticGroup (Fin n) F := by
    simp [SymplecticGroup.fromBlocks_mem_iff, smul_smul]
  have he : bigCell ⟨(v:F) • X.val,X.property.smul _⟩ =
      fromBlocks ((↑v⁻¹:F) • 1) 0 0 ((v:F) • 1) * similitude v (bigCell X) := by
    simp [bigCell,similitude_blocks,fromBlocks_multiply,smul_smul]
  change f (bigCell ⟨(v:F) • X.val, X.property.smul _⟩ * g) =
    χ (v:F)^n * f (similitude v (bigCell X) * g)
  rw [he, Matrix.mul_assoc, hf.2.1 _ _ _ hP, det_smul, det_one, Fintype.card_fin, mul_one,
    hχ.map_pow]

theorem StandardSection.scale (hf : StandardSection π χ j f)
    (hχ : TameQuadratic π χ) (u : Oˣ) (X : Sym n F) :
    f (bigCell ⟨algebraMap O F (u:O) • X.val,X.property.smul _⟩) =
      χ (algebraMap O F (u:O))^(n+j.val) * f (bigCell X) := by
  simpa only [Matrix.mul_one, hf.similitude_apply hχ u, pow_add, mul_assoc]
    using hf.1.similitude_bigCell hχ u X 1

theorem StandardSection.scale_weyl (hf : StandardSection π χ j f)
    (hχ : TameQuadratic π χ) (u : Oˣ) (i : Fin (n+1)) (X : Sym n F) :
    f (bigCell ⟨algebraMap O F (u:O) • X.val,X.property.smul _⟩ * (weyl O i).map (algebraMap O F)) =
      χ (algebraMap O F (u:O))^(n+i.val+j.val) * f (bigCell X * (weyl O i).map (algebraMap O F)) := by
  rw [hf.1.similitude_bigCell hχ u, pow_add, pow_add, mul_assoc, mul_assoc,
    ← hf.similitude_apply hχ u, similitude_mul, similitude_map, hf.1.similitude_weyl hχ u,
    ← mul_assoc (χ _ ^ i.val) (χ _ ^ i.val), ← sq, ← pow_mul, Nat.mul_comm i.val 2, pow_mul,
    hχ.2.2.1 _ u.isUnit, one_pow, one_mul]

end RamifiedSiegelSeries.Local
