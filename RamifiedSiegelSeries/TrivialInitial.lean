module

public import RamifiedSiegelSeries.TrivialSeries

/-! # Descent operator on the rank polynomial and the all-unit base case -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {ω : F → ℂ} [∀ i, Fintype (Level π i)]
    {m e : ℕ} {A : Fin m → ℕ} {α : Fin m → O} {a : O} {z : ℂ}

/-- This tridiagonal operator acts on the rank-generating variable Y. -/
def descent (p : Params) (m : ℕ) (f : ℂ → ℂ) (Y : ℂ) :=
  (1-p.T*Y)*(1+p.q*p.T*Y)*f Y + scale p m * (Y-1)*(Y+p.q)*f (Y/p.q)

def Rec (hψ : ConductorZero π ψ) (ω : F → ℂ) (z : ℂ) (A : Fin m → ℕ)
    (α : Fin m → O) (a : O) (e : ℕ) (σ Y : ℂ) : Prop :=
  let p := seriesParams hψ ω z σ
  (1-scale p (m+1)) * series hψ (Fin.cons e A) (Fin.cons a α) σ Y +
    gunjiStep hψ ω z A α a e σ * Y * series hψ A α σ Y =
      descent p m (series hψ A α (σ-1)) Y

structure Aux (π : O) [Finite (Level π 1)] (ω : F → ℂ) (z : ℂ) : Prop where
  hp : Irreducible π
  ht : IsUnit (2:O)
  hω : TameQuadratic π ω
  hsq : ∀ x, x ≠ 0 → ω x^2 = 1
  hπ : ω (algebraMap O F π) = 1
  hz : z^2 = (Nat.card (Level π 1) : ℂ)

variable (H : Aux π ω z) (hψ : ConductorZero π ψ)

include H

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] in
theorem Aux.ne : z ≠ 0 := fun h => (H.hz.trans_ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  (by simp [h])

omit [IsFractionRing O F] in
theorem Aux.g4 (σ : ℂ) : (seriesParams hψ ω z σ).g^4 = 1 := by
  let _ := Fintype.ofFinite (Level π 1)
  have he := H.hω.gauss_sq H.hp hψ (isUnit_one (M := O)).neg
  have hn := H.ne
  change (rankOneGauss hψ ω (-1) / z)^4 = 1
  rw [show 4=2*2 by decide,pow_mul,div_pow,he,← H.hz,mul_div_cancel_right₀ _ (pow_ne_zero _ hn),
    H.hsq _ (neg_ne_zero.mpr one_ne_zero)]

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] in
theorem Aux.shift (σ : ℂ) : seriesParams hψ ω z (σ-1) = raiseParam (seriesParams hψ ω z σ) := by
  have hq : (Nat.card (Level π 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [seriesParams,raiseParam,Params.q,H.hz,show -(σ-1) = 1 + -σ by ring,
    Complex.cpow_add _ _ hq,Complex.cpow_one]

theorem series_empty (α : Fin 0 → O) (σ Y : ℂ) :
    series hψ 0 α σ Y = 1 := by
  let S : Sym 0 O := ⟨0,isSymm_zero⟩
  have hc : TameQuadratic π (χAt π ω σ) :=
    H.hω.inducing_tame H.hp (inverseNorm_spec F H.hp) 0 (center 0 σ)
  have hw (χ : F → ℂ) (hχ : TameQuadratic π χ) (y : ℂ) :
      sectionWeight π (generator π χ y 0) 1 (reduceSym π 1 S) = 1 := by
    rw [(generator_ramified H.hp hχ y _).toSiegel.sectionWeight_reduce H.hp.ne_zero]
    have he : fractionSym F π 1 S =
        (⟨diagonal (fun _ => 0),isSymm_diagonal _⟩ : Sym 0 F) :=
      Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
    rw [he,generator_diag H.hp hχ _ _ 0 le_rfl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)]
    simp [hχ.one]
  rw [series,show (∑ i, (0 : Fin 0 → ℕ) i) = 0 by simp,coeff,periodSum,weightedSum,
    sum_eq_single (reduceSym π 1 S)]
  · rw [generator_factor H.hp H.ht H.hω H.hsq,hw _ H.hω,hw _ hc]
    simp [pair,AddChar.map_zero_eq_one]
  · exact fun X _ h => (h (Subtype.ext (Matrix.ext fun i => Fin.elim0 i))).elim
  · simp

theorem series_unit_shift (hα : ∀ i, IsUnit (α i)) (σ Y : ℂ) :
    let p := seriesParams hψ ω z σ
    (1-p.T*Y)*(1+p.q*p.T*Y)*series hψ 0 α (σ-1) Y =
        ratio p (signs ω α) Y * series hψ 0 α σ Y ∧
      series hψ 0 α (σ-1) (Y/p.q) = series hψ 0 α σ Y := by
  let p := seriesParams hψ ω z σ
  have hz : p.z ≠ 0 := H.ne
  have hπ : p.pi = 1 := by simp [p,seriesParams,H.hπ]
  have hq : p.q ≠ 0 := pow_ne_zero 2 hz
  have hg := H.g4 hψ σ
  induction m with
  | zero =>
    simp only [series_empty H hψ, ratio,disc,Fintype.prod_empty]
    norm_num
    ring
  | succ m ih =>
    let β := fun i : Fin m => α i.succ
    have hb (i : Fin m) : IsUnit (β i) := hα _
    have he : Fin.cons (α 0) β = α := by
      funext i; cases i using Fin.cases <;> simp [β]
    have h0 : Fin.cons 0 (0 : Fin m → ℕ) = (0 : Fin (m+1) → ℕ) := by
      funext i; cases i using Fin.cases <;> simp
    obtain ⟨hx,hy⟩ := ih hb
    let u := signs ω β
    let v := ω (algebraMap O F (-α 0))
    have hu (i : Fin m) : u i^2 = 1 := H.hω.2.2.1 _ (hb i).neg
    have hv : v^2 = 1 := H.hω.2.2.1 _ (hα 0).neg
    have hc := ratio_cons hz hg hπ hu hv Y
    have hs : unitFactor (raiseParam p) u v * (Y/p.q) = unitFactor p u v * Y := by
      rw [unitFactor,unitFactor,P_raise,show V (raiseParam p) (m+1) v = V p (m+1) v from rfl,
        pow_one]
      field_simp
    dsimp only
    rw [← he,← h0,signs_cons]
    simp only [series_unit H.hp H.ht hψ H.hω H.hsq H.hπ H.hz hb (hα 0),H.shift hψ]
    constructor
    · change _ * ((1+unitFactor (raiseParam p) u v*Y)*_) = _
      rw [mul_left_comm, hx,← mul_assoc,hc,mul_assoc]
    rw [hy,hs]

theorem rec_unit (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (σ Y : ℂ) :
    Rec hψ ω z (0 : Fin m → ℕ) α a 0 σ Y := by
  let p := seriesParams hψ ω z σ
  have hz : p.z ≠ 0 := H.ne
  have hπ : p.pi = 1 := by simp [p,seriesParams,H.hπ]
  obtain ⟨hx,hy⟩ := series_unit_shift H hψ hα σ Y
  unfold Rec
  dsimp only
  rw [series_unit H.hp H.ht hψ H.hω H.hsq H.hπ H.hz hα ha,descent,hx,hy,gunjiStep,
    ← mul_assoc,← add_mul,scale,unit_coefficient hz hπ,scale,add_mul]

end RamifiedSiegelSeries.Local.Trivial
