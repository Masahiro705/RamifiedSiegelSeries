module

public import RamifiedSiegelSeries.GlobalPluckerMinor
public import RamifiedSiegelSeries.GlobalHeckeRepresentatives

/-!
# Arithmetic cusp weights on the oriented integral Plücker image

The standard section has absolute value zero or one on integral
symplectic arguments. Its left transformation law involves just the
orientation of the bottom rows. Right translation by the integral
level subgroup contributes the character of the lower determinant.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Local

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ}

def weight (π : O) (χ : F → ℂ) (i : Fin (n+1)) (g : symplecticGroup (Fin n) ℤ) : ℂ :=
  standardSection π χ i ((Int.castRingHom F).mapMatrix g.val)

theorem cast_symplectic (O : Type*) [CommRing O] (g : symplecticGroup (Fin n) ℤ) :
    (Int.castRingHom O).mapMatrix g.val ∈ symplecticGroup (Fin n) O := by
  have h : GlobalHecke.Gamma 1 g.val := ⟨g.property,Subsingleton.elim _ _⟩
  exact (h.map (show ((1:ℕ) : O) = 1 by simp)).1

theorem weight_integral (π : O) (χ : F → ℂ) (i : Fin (n+1)) (g : symplecticGroup (Fin n) ℤ) :
    weight π χ i g = standardSection π χ i
      (((Int.castRingHom O).mapMatrix g.val).map (algebraMap O F)) := by
  unfold weight
  congr 1
  ext a b
  simp

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    (hp : Irreducible π) (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)

include hp hm hn hq

theorem weight_norm_one (i : Fin (n+1)) (g : symplecticGroup (Fin n) ℤ)
    (hw : weight π χ i g ≠ 0) : ‖weight π χ i g‖ = 1 := by
  rw [weight_integral] at hw ⊢
  have hs := standardSection_standard hp.not_isUnit hm hn hq i
  obtain ⟨P,Q,D,a,b,c,d,hP,hk,hc,hd,he⟩ := hs.2.2 _ hw
  rw [he,hs.1.2.2 _ _ _ _ hk (fun u v => by simpa using hc u v),
    hs.1.2.1 _ _ _ hP,hs.2.1,mul_one,norm_mul,hm.2 d.det hd,one_mul]
  rw [Matrix.mul_assoc,← Matrix.map_mul] at he
  obtain ⟨A,B,E,hA,_,he'⟩ :=
    integral_parabolic (cast_symplectic O g) (mul_mem (weyl_symplectic O i) hk) he
  rw [fromBlocks_map,fromBlocks_inj] at he'
  rw [← he'.2.2.2,← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact hm.2 _ ((isUnit_iff_isUnit_det _).mp (long_parabolic_det hA))

theorem weight_norm (i : Fin (n+1)) (g : symplecticGroup (Fin n) ℤ) :
    ‖weight π χ i g‖ ≤ 1 := by
  by_cases hw : weight π χ i g = 0
  · simp [hw]
  exact (weight_norm_one hp hm hn hq i g hw).le

theorem weight_left (i : Fin (n+1)) (g h : symplecticGroup (Fin n) ℤ)
    (hc : g.val.toBlocks₂₁ = 0) :
    weight π χ i (g*h) = χ (g.val.toBlocks₂₂.det : F) * weight π χ i h := by
  have hs := standardSection_standard hp.not_isUnit hm hn hq i
  have hg := cast_symplectic F g
  unfold weight
  change standardSection π χ i ((Int.castRingHom F).mapMatrix (g.val * h.val)) = _
  rw [map_mul]
  rw [← fromBlocks_toBlocks g.val,hc,RingHom.mapMatrix_apply,fromBlocks_map,
    Matrix.map_zero _ (map_zero _)] at hg ⊢
  rw [hs.1.2.1 _ _ _ hg,toBlocks_fromBlocks₂₂,← RingHom.mapMatrix_apply,← RingHom.map_det]
  rfl

theorem weight_eq (i : Fin (n+1)) {g h : symplecticGroup (Fin n) ℤ}
    (he : plucker g = plucker h) : weight π χ i g = weight π χ i h := by
  have hc := (plucker_eq_or_neg_iff g h).mp (Or.inl he)
  have e := plucker_right (a := 1) (g := g) (h := h) (by rw [one_smul,he]) h⁻¹
  rw [mul_inv_cancel,one_smul] at e
  have hd : (g*h⁻¹).val.toBlocks₂₂.det = 1 :=
    (congrFun e Sum.inr).trans plucker_identity
  have h1 : χ 1 = 1 := by simpa using hn 1 (by simp)
  have hw := weight_left hp hm hn hq i (g*h⁻¹) h hc
  rwa [inv_mul_cancel_right,hd,Int.cast_one,h1,one_mul] at hw

theorem weight_right (i : Fin (n+1)) (g : symplecticGroup (Fin n) ℤ) {p : ℕ}
    (hπ : (p:O) = π) {η : symplecticGroup (Fin n) ℤ} (hη : GlobalHecke.Gamma p η.val) :
    weight π χ i (g*η) = χ (η.val.toBlocks₂₂.det : F) * weight π χ i g := by
  have hs := standardSection_standard hp.not_isUnit hm hn hq i
  obtain ⟨hk,hc⟩ := hη.map hπ
  rw [weight_integral,weight_integral]
  change standardSection π χ i (((Int.castRingHom O).mapMatrix (g.val * η.val)).map
    (algebraMap O F)) = _
  rw [map_mul,Matrix.map_mul]
  rw [← fromBlocks_toBlocks η.val,RingHom.mapMatrix_apply,fromBlocks_map] at hk
  rw [← fromBlocks_toBlocks η.val,RingHom.mapMatrix_apply (Int.castRingHom O) (fromBlocks _ _ _ _),
    fromBlocks_map,toBlocks_fromBlocks₂₂,hs.1.2.2 _ _ _ _ hk hc]
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  simp

theorem weight_neg (i : Fin (n+1)) {g h : symplecticGroup (Fin n) ℤ}
    (he : plucker g = -plucker h) :
    weight π χ i g = χ (-1) * weight π χ i h := by
  have hc := (plucker_eq_or_neg_iff g h).mp (Or.inr he)
  have e := plucker_right (a := -1) (g := g) (h := h) (by rw [neg_one_smul,he]) h⁻¹
  rw [mul_inv_cancel,neg_one_smul] at e
  have hd : (g*h⁻¹).val.toBlocks₂₂.det = -1 := by
    change plucker (g*h⁻¹) Sum.inr = -1
    rw [e,Pi.neg_apply,plucker_identity]
  have hw := weight_left hp hm hn hq i (g*h⁻¹) h hc
  rwa [inv_mul_cancel_right,hd,Int.cast_neg,Int.cast_one] at hw

/-- Integral cusp weights depend only on the restriction to the units.
The exponent of the inducing parameter may therefore vary freely. -/
theorem weight_parameter {ψ : F → ℂ} (hm' : UnitParameter O ψ)
    (hn' : ∀ t : O, π ∣ t-1 → ψ (algebraMap O F t) = 1)
    (hq' : ∀ t : O, IsUnit t → (ψ (algebraMap O F t))^2 = 1)
    (heq : ∀ t : O, IsUnit t → χ (algebraMap O F t) = ψ (algebraMap O F t))
    (i : Fin (n+1)) (g : symplecticGroup (Fin n) ℤ) :
    weight π χ i g = weight π ψ i g := by
  have hs := standardSection_standard hp.not_isUnit hm hn hq i
  have hs' := standardSection_standard hp.not_isUnit hm' hn' hq' i
  rw [weight_integral,weight_integral]
  by_cases hc : InStandardCell π i (((Int.castRingHom O).mapMatrix g.val).map (algebraMap O F))
  · obtain ⟨P,Q,D,a,b,c,d,hP,hk,hc,hd,he⟩ := hc
    have hc' (u v) : π^1 ∣ c u v := by simpa using hc u v
    rw [he,hs.1.2.2 _ _ _ _ hk hc',hs'.1.2.2 _ _ _ _ hk hc',
      hs.1.2.1 _ _ _ hP,hs'.1.2.1 _ _ _ hP,hs.2.1,hs'.2.1,heq d.det hd]
    rw [Matrix.mul_assoc,← Matrix.map_mul] at he
    obtain ⟨A,B,E,hA,_,he'⟩ :=
      integral_parabolic (cast_symplectic O g) (mul_mem (weyl_symplectic O i) hk) he
    rw [fromBlocks_map,fromBlocks_inj] at he'
    rw [← he'.2.2.2,← RingHom.mapMatrix_apply,← RingHom.map_det,
      heq _ ((isUnit_iff_isUnit_det _).mp (long_parabolic_det hA))]
  · rw [not_ne_iff.mp (mt (hs.2.2 _) hc),not_ne_iff.mp (mt (hs'.2.2 _) hc)]

end RamifiedSiegelSeries.Spherical
