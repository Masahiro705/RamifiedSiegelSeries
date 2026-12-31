module

public import RamifiedSiegelSeries.FlagArithmeticDefs

/-! # Reduction of integral Weyl representatives and their section values -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Flag.Arithmetic
open Matrix Local Local.PadicModel Elliptic
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

abbrev M (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)
def C (p : ℕ) (P : Plane) : M p := (Int.castRingHom (ZMod p)).mapMatrix (liftFrame P).val.toBlocks₂₁
def D (p : ℕ) (P : Plane) : M p := (Int.castRingHom (ZMod p)).mapMatrix (liftFrame P).val.toBlocks₂₂

structure Cell (p : ℕ) [Fact p.Prime] (ω : ℚ_[p] → ℂ) (P : Plane) (j : Fin (2+1)) where
  E : M p
  a : M p
  b : M p
  d : M p
  unitE : E.det ≠ 0
  ad : aᵀ * d = 1
  left : C p P = E * ((weyl (ZMod p) j).toBlocks₂₁ * a)
  right : D p P = E * ((weyl (ZMod p) j).toBlocks₂₁ * b + (weyl (ZMod p) j).toBlocks₂₂ * d)
  val : ∀ i, planeWeight p ω i P =
    if j=i then legendre p d.det * legendre p E.det else 0

lemma legendre_unit (hω : TameQuadratic (p:ℤ_[p]) ω)
    {a : Matrix (Fin 2) (Fin 2) ℤ_[p]} (h : IsUnit a.det) :
    ω (algebraMap ℤ_[p] ℚ_[p] a.det) = legendre p (PadicInt.toZMod.mapMatrix a).det := by
  rw [← RingHom.map_det]
  exact (Hasse.legendre_eq hω h).symm

theorem cell_exists (h2 : p ≠ 2) (hω : TameQuadratic (p:ℤ_[p]) ω) (P : Plane) :
    ∃ j, Nonempty (Cell p ω P j) := by
  have hp := PadicInt.irreducible_p (p := p)
  let φ := algebraMap ℤ_[p] ℚ_[p]
  have hg := cast_symplectic ℤ_[p] (liftFrame P)
  obtain ⟨j,⟨A,B,U,a,b,c,d,hU,hk,hc,hd,he⟩,_⟩ := weyl_partition hp (two_unit p h2) hω
    (SymplecticGroup.map_mem hg φ)
  have he' := he
  rw [Matrix.mul_assoc, ← Matrix.map_mul] at he'
  obtain ⟨A',B',E,hE,hG,hE'⟩ := integral_parabolic hg (mul_mem (weyl_symplectic ℤ_[p] j) hk) he'
  rw [fromBlocks_map,fromBlocks_inj] at hE'
  let ρ : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  have hz : ρ.mapMatrix c = 0 := by
    ext i k
    change PadicInt.toZMod (c i k) = 0
    rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    exact hc i k
  have hI : (Int.castRingHom (ZMod p)).mapMatrix (liftFrame P).val =
      ρ.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix (liftFrame P).val) := by ext; simp
  have hw : ρ.mapMatrix (weyl ℤ_[p] j) = weyl (ZMod p) j := by
    rw [RingHom.mapMatrix_apply,weyl,fromBlocks_map,weyl]
    congr 1 <;> ext i k <;> simp [diagonal_apply, Matrix.one_apply, apply_ite ρ]
    split <;> simp
  rw [hG,map_mul,map_mul,hw,RingHom.mapMatrix_apply ρ (fromBlocks A' B' 0 E),fromBlocks_map,
    Matrix.map_zero _ (map_zero _),RingHom.mapMatrix_apply ρ (fromBlocks a b c d),
    fromBlocks_map,← RingHom.mapMatrix_apply ρ c,hz,← fromBlocks_toBlocks (weyl (ZMod p) j),
    fromBlocks_multiply,fromBlocks_multiply] at hI
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] at hI
  have hu := (isUnit_iff_isUnit_det _).mp (long_parabolic_det hE)
  refine ⟨j,⟨⟨ρ.mapMatrix E,ρ.mapMatrix a,ρ.mapMatrix b,ρ.mapMatrix d,?_,?_,?_,?_,?_⟩⟩⟩
  · rw [← RingHom.map_det]
    exact (hu.map ρ).ne_zero
  · have h := congrArg ρ.mapMatrix (SymplecticGroup.fromBlocks_mem_iff.mp hk).2.2
    simp only [map_sub,map_mul,map_one,RingHom.mapMatrix_apply,Matrix.transpose_map] at h
    change c.map ρ = 0 at hz
    rw [hz,transpose_zero,Matrix.zero_mul,sub_zero] at h
    exact h
  · exact congrArg Matrix.toBlocks₂₁ hI
  · exact congrArg Matrix.toBlocks₂₂ hI
  · intro i
    have hs := standardSection_tame hp hω i
    rw [planeWeight_eq,weight_integral,he,hs.1.2.2 _ _ _ _ hk
      (fun x y => by simpa using hc x y),hs.1.2.1 _ _ _ hU,hs.weyl_apply hp,
      ← hE'.2.2.2,← RingHom.mapMatrix_apply,← RingHom.map_det,legendre_unit hω hd,
      legendre_unit hω hu,mul_ite,mul_one,mul_zero,mul_ite,mul_zero]

end RamifiedSiegelSeries.Spherical.Flag.Arithmetic
