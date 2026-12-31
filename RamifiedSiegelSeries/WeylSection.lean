module

public import RamifiedSiegelSeries.WeylTransport

/-! # Existence and uniqueness of normalized ramified standard sections

The value on P wₜ Γ₀ is the product of the two determinant characters.
We prove this is independent of all decompositions by a stabilizer
calculation. The function is extended by zero on all other matrices.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix
open scoped Classical
variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {t : Fin (n+1)} {x y : Block n F} {z z' : ℂ}

/-- No choices of Bruhat factors or lifts are fixed in the definition. -/
def standardSection (π : O) (χ : F → ℂ) (t : Fin (n+1)) (x : Block n F) : ℂ :=
  if h : ∃ z, Transports π χ x ((weyl O t).map (algebraMap O F)) z then h.choose else 0

variable [IsFractionRing O F] [IsLocalRing O]

section Covariance

variable (hnu : ¬IsUnit π) (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)
include hnu hm hn hq

theorem Transports.stabilizer
    (h : Transports π χ ((weyl O t).map (algebraMap O F))
      ((weyl O t).map (algebraMap O F)) z) : z = 1 := by
  obtain ⟨P,Q,D,a,b,c,d,_,hk,hc,he,rfl⟩ := h
  rw [Matrix.mul_assoc, ← Matrix.map_mul] at he
  obtain ⟨A,B,E,hp,hw,he'⟩ :=
    integral_parabolic (weyl_symplectic O t) (mul_mem (weyl_symplectic O t) hk) he
  rw [← Matrix.mul_assoc] at hw
  rw [fromBlocks_map, fromBlocks_inj] at he'
  rw [← he'.2.2.2, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact weyl_stabilizer hnu hm hn hq t hp hk hc hw

theorem Transports.unique (h : Transports π χ x ((weyl O t).map (algebraMap O F)) z)
    (h' : Transports π χ x ((weyl O t).map (algebraMap O F)) z') : z = z' := by
  obtain ⟨r,hr⟩ := h.reverse
  have h₁ := (hr.trans h hnu hm hn).stabilizer hnu hm hn hq
  have h₂ := (hr.trans h' hnu hm hn).stabilizer hnu hm hn hq
  exact mul_left_cancel₀ (left_ne_zero_of_mul (h₁.trans_ne one_ne_zero)) (h₁.trans h₂.symm)

theorem standardSection_value
    (h : Transports π χ x ((weyl O t).map (algebraMap O F)) z) :
    standardSection π χ t x = z := by
  unfold standardSection
  split
  · rename_i he
    exact he.choose_spec.unique hnu hm hn hq h
  · rename_i hn'
    exact (hn' ⟨z,h⟩).elim

theorem standardSection_transport (t : Fin (n+1)) (h : Transports π χ y x z) :
    standardSection π χ t y = z * standardSection π χ t x := by
  by_cases he : ∃ z', Transports π χ x ((weyl O t).map (algebraMap O F)) z'
  · obtain ⟨v,hv⟩ := he
    rw [standardSection_value hnu hm hn hq hv]
    exact standardSection_value hnu hm hn hq (h.trans hv hnu hm hn)
  obtain ⟨r,hr⟩ := h.reverse
  have he' : ¬∃ z', Transports π χ y ((weyl O t).map (algebraMap O F)) z' := by
    rintro ⟨v,hv⟩
    exact he ⟨_, hr.trans hv hnu hm hn⟩
  simp [standardSection, he, he']

theorem standardSection_standard (t : Fin (n+1)) :
    StandardSection π χ t (standardSection π χ t) := by
  have h1 : χ 1 = 1 := by simpa using hn 1 (by simp)
  refine ⟨⟨fun a ha => hn a (by simpa using ha), ?_, ?_⟩,
    standardSection_value hnu hm hn hq (Transports.refl π h1 _), ?_⟩
  · intro P Q D hp x
    exact standardSection_transport hnu hm hn hq t (Transports.left π h1 hp x)
  · intro a b c d hk hc x
    exact standardSection_transport hnu hm hn hq t
      (Transports.right h1 hk (fun i j => by simpa using hc i j) x)
  · intro x hx
    unfold standardSection at hx
    split at hx
    · rename_i he
      obtain ⟨z,P,Q,D,a,b,c,d,hp,hk,hc,hx',_⟩ := he
      exact ⟨P,Q,D,a,b,c,d,hp,hk,hc,(long_level_units hnu hk hc 0).2,hx'⟩
    · exact (hx rfl).elim

end Covariance

omit [IsFractionRing O F] [IsLocalRing O] in
theorem StandardSection.unique {f g : Block n F → ℂ}
    (hf : StandardSection π χ t f) (hg : StandardSection π χ t g) : f = g := by
  funext x
  by_cases he : InStandardCell π t x
  · obtain ⟨P,Q,D,a,b,c,d,hp,hk,hc,_,rfl⟩ := he
    have hd (i j) : π^1 ∣ c i j := by rw [pow_one]; exact hc i j
    rw [hf.1.2.2 _ _ _ _ hk hd, hg.1.2.2 _ _ _ _ hk hd,
      hf.1.2.1 _ _ _ hp, hg.1.2.1 _ _ _ hp, hf.2.1, hg.2.1]
  exact (not_ne_iff.mp (mt (hf.2.2 x) he)).trans (not_ne_iff.mp (mt (hg.2.2 x) he)).symm

end RamifiedSiegelSeries.Local
