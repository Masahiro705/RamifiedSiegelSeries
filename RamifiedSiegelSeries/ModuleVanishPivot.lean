module

public import RamifiedSiegelSeries.ModuleVanishCount
public import RamifiedSiegelSeries.GunjiRank

/-!
# A Gaussian weight with two signs and scaled hyperbolic planes

The first two lines have coefficients u and πv. The signs χ(u) and χ(v)
determine the signs of the two polynomial variables independently. Each
scaled hyperbolic plane multiplies the second variable by q.
-/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.ModuleVanish
open Finset Matrix GunjiPivot
open scoped Classical

private theorem scalar_factor {q u v δ G w : ℂ} (hq : q ≠ 0)
    (hu : u = δ * v) (hv : v ^ 2 = 1) (a b k : ℕ) :
    (u^(k+1) * v^k) * ((q⁻¹)^(k+1) * w * G) *
      (((q⁻¹)^k)^a * ((q⁻¹)^(k+1))^b) =
      (δ * (q⁻¹)^(a+b+1))^(k+1) * w * (G*v*q^a) := by
  have he : u^(k+1) * v^k = δ^(k+1)*v := by
    rw [hu,mul_pow,mul_assoc,pow_succ v,mul_comm (v^k),mul_assoc v,
      ← pow_two,← pow_mul,Nat.mul_comm k,pow_mul,hv,one_pow,mul_one]
  rw [he,mul_pow δ,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm (a+b+1),
    Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.succ_mul k a, pow_add _ ((k*a+a)+_),
    pow_add _ (k*a+a),pow_add _ (k*a) a]
  rw [inv_pow q a]
  field_simp

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {ψ : AddChar F ℂ} {χ : F → ℂ}
    [∀ r, Fintype (Level π r)] [IsDomain O] [IsDiscreteValuationRing O]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hψ : ConductorZero π ψ)
    (hχ : TameQuadratic π χ) {u v : O} (hu : IsUnit u) (hv : IsUnit v)

include hp ht hχ hu

private theorem mean_scale {w : O} (hw : IsUnit w) (k : ℕ) :
    meanAt hψ (u*w) k = χ (algebraMap O F u)^k * meanAt hψ w k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [mean_zero,mean_zero,pow_zero,mul_one]
  | one =>
    rw [mean_one hp ht hψ hχ (hu.mul hw), mean_one hp ht hψ hχ hw,map_mul,hχ.1,pow_one]
    ring
  | more k ih _ =>
    rw [mean_step hp ht hψ (hu.mul hw), mean_step hp ht hψ hw,ih,
      pow_add,hχ.2.2.1 _ hu,mul_one,mul_assoc]

variable [IsFractionRing O F] {a b : ℕ} {δ : ℂ}
    (hδ : χ (algebraMap O F u) = δ * χ (algebraMap O F v))
    (hπ : (χ (algebraMap O F π))⁻¹ = δ * (Nat.card (Level π 1) : ℂ)⁻¹ ^ (a+b+1))

include hv hδ hπ

private theorem pivot {r : ℕ} (x : Level π r) :
    scalarMean (hψ.level r) (residue π r u * x) *
      scalarMean (hψ.level r) (residue π r π * residue π r v * x) *
      ((scalarMean (hψ.level r) (residue π r π * x) *
        scalarMean (hψ.level r) (-residue π r π * x)) ^ a *
       (scalarMean (hψ.level r) x * scalarMean (hψ.level r) (-x)) ^ b) =
      if x = 0 then 1 else pivotValue π χ r x *
        (rankOneGauss hψ χ (-1) * χ (algebraMap O F v) * (Nat.card (Level π 1) : ℂ)^a) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [ite_eq_right hx]
  obtain ⟨z,rfl⟩ := residue_surjective _ _ x
  have hz : z ≠ 0 := fun h => hx (by simp [h])
  obtain ⟨j,w,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz hp
  have hj : j < r := by
    by_contra! he
    exact hx ((residue_zero_iff _ _ _).mpr (dvd_mul_of_dvd_right (pow_dvd_pow π he) _))
  let k := r-j-1
  have hk : k+1 ≤ r := by omega
  have hk' : k ≤ r := by omega
  have h1 : (w:O) * π^j = π^(r-(k+1)) * w := by rw [show r-(k+1) = j by omega,mul_comm]
  have h2 : residue π r π * residue π r (π^(r-(k+1)) * w) =
      residue π r (π^(r-k) * w) := by
    rw [← map_mul,← mul_assoc,← pow_succ',show r-(k+1)+1 = r-k by omega]
  have scale (c : O) (l : ℕ) : residue π r c * residue π r (π^(r-l)*w) =
      residue π r (π^(r-l)*(c*w)) := by rw [← map_mul,mul_left_comm]
  rw [h1,neg_mul,mul_comm (residue π r π) (residue π r v),mul_assoc _ (residue π r π),
    h2,scale u (k+1),scale v k,← map_neg,← mul_neg,← map_neg,← mul_neg,
    GunjiPivot.lower hψ _ hk,GunjiPivot.lower hψ _ hk',GunjiPivot.lower hψ _ hk',GunjiPivot.lower hψ _ hk',
    GunjiPivot.lower hψ _ hk,GunjiPivot.lower hψ _ hk,pivotValue_layer hp hχ hk w.isUnit,hπ,
    mean_scale hp ht hψ hχ hu w.isUnit,mean_scale hp ht hψ hχ hv w.isUnit,
    mul_mul_mul_comm _ (meanAt _ _ (k+1)) _ (meanAt _ _ k),
    consecutive hp ht hψ hχ w.isUnit,hyperbolic hp ht hψ hχ w.isUnit,
    hyperbolic hp ht hψ hχ w.isUnit]
  exact scalar_factor (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hδ (hχ.2.2.1 v hv) a b k

variable {n r : ℕ}

private theorem diagonal_weight (d : Fin n → Level π r) :
    weight (hψ.level r) (residue π r π) (residue π r u) (residue π r v) a b
      ⟨diagonal d,isSymm_diagonal _⟩ =
    sectionWeight π (generator π χ
      (rankOneGauss hψ χ (-1) * χ (algebraMap O F v) * (Nat.card (Level π 1) : ℂ)^a) n) r
      ⟨diagonal d,isSymm_diagonal _⟩ := by
  induction n with
  | zero =>
    rw [sectionWeight]
    have he (X : Sym 0 F) : X = ⟨diagonal 0,isSymm_diagonal _⟩ :=
      Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
    rw [he (fractionSym F π r _),generator_diag hp hχ _ _ 0 le_rfl
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)]
    simp [weight,hχ.one]
  | succ n ih =>
    let e : Fin n → Level π r := fun i => d i.succ
    let S : Sym n (Level π r) := ⟨diagonal e,isSymm_diagonal _⟩
    have he : (⟨diagonal d,isSymm_diagonal _⟩ : Sym (n+1) (Level π r)) =
        border (d 0) 0 S := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [diagonal_apply,S,e]
      exact fun h => ((Fin.succ_ne_zero _) h.symm).elim
    rw [he,generator_weight hp ht hχ,← pivot hp ht hψ hχ hu hv hδ hπ,← ih e]
    change _ = _ * weight _ _ _ _ _ _ S
    simp only [weight,formMean_border,one_mul,neg_one_mul,mul_pow]
    ring

theorem generator_eq (S : Sym n (Level π r)) :
    weight (hψ.level r) (residue π r π) (residue π r u) (residue π r v) a b S =
    sectionWeight π (generator π χ
      (rankOneGauss hψ χ (-1) * χ (algebraMap O F v) * (Nat.card (Level π 1) : ℂ)^a) n) r S := by
  obtain ⟨g,hg,d,hd⟩ := finite_diagonal F hp ht S
  have hG : IsUnit (reduceMatrix π r g) := hg.map (residue π r).mapMatrix
  rw [← GunjiRank.generator_congr hp hχ _ S _ hG,hd,
    ← diagonal_weight hp ht hψ hχ hu hv hδ hπ,← hd]
  simp only [weight,formMean_congruence _ _ hG]

end RamifiedSiegelSeries.Local.ModuleVanish
