module

public import RamifiedSiegelSeries.GlobalHeckeExpansion

/-!
# Independence of integral representatives for the local action

For quadratic or trivial character on the units, multiply the term of
an integral representative by the character of its upper-left determinant.
The same factor occurs in the classical slash action. The proof applies
to any system of representatives of the integral orbits.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Local Matrix

variable {n p : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {f : Block n F → ℂ}

theorem dual_mul (g h : Block n ℤ) : dual (g*h) = dual h * dual g := by
  have he : J (Fin n) ℤ * (-J (Fin n) ℤ) = 1 := by rw [Matrix.mul_neg,J_squared,neg_neg]
  rw [dual,dual,dual,transpose_mul,Matrix.mul_assoc _ _ (-J _ ℤ * gᵀ * J _ ℤ),
    ← Matrix.mul_assoc (J _ ℤ),← Matrix.mul_assoc (J _ ℤ),he,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem Gamma.dual {k : Block n ℤ} (hk : Gamma p k) :
    Gamma p (GlobalHecke.dual k) := by
  have h := hk.inv
  rw [SymplecticGroup.coe_inv] at h
  exact h

theorem dual_bottom (k : Block n ℤ) : (dual k).toBlocks₂₂ = k.toBlocks₁₁ᵀ := by
  rw [← fromBlocks_toBlocks k,dual,fromBlocks_transpose]
  simp [J,fromBlocks_neg,fromBlocks_multiply]

theorem Gamma.map (hπ : (p:O) = π) {k : Block n ℤ} (hk : Gamma p k) :
    (Int.castRingHom O).mapMatrix k ∈ symplecticGroup (Fin n) O ∧
      ∀ i j, π^1 ∣ (Int.castRingHom O).mapMatrix k.toBlocks₂₁ i j := by
  refine ⟨?_,?_⟩
  · have h := hk.1
    rw [← fromBlocks_toBlocks k] at h ⊢
    rw [SymplecticGroup.fromBlocks_mem_iff] at h
    rw [RingHom.mapMatrix_apply,fromBlocks_map,SymplecticGroup.fromBlocks_mem_iff]
    simp only [← transpose_map,← Matrix.map_mul,h.1,h.2.1,true_and]
    have he := congrArg (Int.castRingHom O).mapMatrix h.2.2
    rw [map_sub,map_one] at he
    exact he
  · obtain ⟨V,hV⟩ := divide_block hk.2
    intro i j
    rw [pow_one,hV,← hπ]
    change (p:O) ∣ (((p:ℤ)*V i j : ℤ) : O)
    rw [Int.cast_mul,Int.cast_natCast]
    exact dvd_mul_right _ _

theorem normalized_product (p : ℕ) (x : Block n F) (k g : Block n ℤ) :
    normalized p x (k*g) = normalized p x g * (Int.castRingHom F).mapMatrix (dual k) := by
  simp only [normalized,dual_mul,map_mul,Matrix.mul_assoc]

def localSummand (p : ℕ) (χ : F → ℂ) (f : Block n F → ℂ) (x : Block n F) (g : Block n ℤ) : ℂ :=
  χ (g.toBlocks₁₁.det : F) * f (normalized p x g)

theorem localSummand_rep (h1 : χ 1 = 1) (x : Block n F) (S : Sym n (ZMod p)) :
    localSummand p χ f x (representative S) = f (normalized p x (representative S)) := by
  rw [localSummand,representative,toBlocks_fromBlocks₁₁,det_one,Int.cast_one,h1,one_mul]

variable [IsLocalRing O] (hπ : (p:O) = π) (hp : Irreducible π)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)
    (hf : RamifiedSection π 1 χ f)
include hπ hp hq hf

theorem localSummand_mul {k : Block n ℤ} (hk : Gamma p k) (x : Block n F)
    (S : Sym n (ZMod p)) :
    localSummand p χ f x (k * representative S) = f (normalized p x (representative S)) := by
  have ht : (k * representative S).toBlocks₁₁ = k.toBlocks₁₁ := by
    rw [← fromBlocks_toBlocks k,representative]
    simp [fromBlocks_multiply]
  obtain ⟨hs,hc⟩ := hk.dual.map hπ
  let r := (Int.castRingHom O)
  have hs' : fromBlocks (r.mapMatrix (dual k).toBlocks₁₁) (r.mapMatrix (dual k).toBlocks₁₂)
      (r.mapMatrix (dual k).toBlocks₂₁) (r.mapMatrix (dual k).toBlocks₂₂) ∈
      symplecticGroup (Fin n) O := by
    rw [← fromBlocks_toBlocks (dual k),RingHom.mapMatrix_apply,fromBlocks_map] at hs
    exact hs
  have hd := (long_level_units hp.not_isUnit hs' (fun i j => by simpa using hc i j) 0).2
  have hsq := hq _ hd
  have h := hf.2.2 _ _ _ _ hs' hc (normalized p x (representative S))
  have he : algebraMap O F (r.mapMatrix (dual k).toBlocks₂₂).det = (k.toBlocks₁₁.det : F) := by
    rw [dual_bottom,← RingHom.map_det,det_transpose]
    simp [r]
  have he' : (fromBlocks (r.mapMatrix (dual k).toBlocks₁₁) (r.mapMatrix (dual k).toBlocks₁₂)
      (r.mapMatrix (dual k).toBlocks₂₁) (r.mapMatrix (dual k).toBlocks₂₂)).map (algebraMap O F)
      = (Int.castRingHom F).mapMatrix (dual k) := by
    simp only [RingHom.mapMatrix_apply]
    rw [← fromBlocks_map,fromBlocks_toBlocks]
    ext i j
    simp [r]
  rw [he',he] at h
  rw [he,sq] at hsq
  rw [localSummand,ht,normalized_product,h,← mul_assoc,hsq,one_mul]

theorem induced_representatives [NeZero p] (r : Orbits p n → Block n ℤ)
    (hr : ∀ o, r o ∈ o.val) (x : Block n F) :
    induced p f x =
      (∑ o : Orbits p n, localSummand p χ f x (r o)) / (Fintype.card (Orbits p n) : ℂ) := by
  have h1 : χ 1 = 1 := by simpa using hf.1 1 (by simp)
  rw [induced_sum,sum_orbits r hr (localSummand p χ f x) (fun _ hk S =>
    (localSummand_mul hπ hp hq hf hk x S).trans (localSummand_rep h1 x S).symm)]
  simp_rw [localSummand_rep h1]

end RamifiedSiegelSeries.GlobalHecke
