module

public import RamifiedSiegelSeries.GlobalHeckeMoment
public import RamifiedSiegelSeries.TrivialTwist
public import RamifiedSiegelSeries.GunjiReflection

/-! # The symmetric pivot sum realized by the actual Siegel section -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Matrix Local Finset
open scoped Classical

variable {K O F : Type*} [Field K] [CommRing O] [Field F] [Algebra O F]
    {π : O} (e : K ≃+* Level π 1) {n : ℕ} {χ : F → ℂ}

def resym (S : Sym n K) : Sym n (Level π 1) :=
  ⟨e.toRingHom.mapMatrix S.val,IsSymm.ext fun _ _ => congrArg e (S.property.apply _ _)⟩

def symbol (χ : F → ℂ) (x : K) := tameResidue π χ (e x)

def kernel (χ : F → ℂ) (Y : ℂ) (n : ℕ) (S : Sym n K) :=
  sectionWeight π (generator π χ (χ (algebraMap O F π) * Y) n) 1 (resym e S)

def value (χ : F → ℂ) (n : ℕ) (S : Sym n K) (i : ℕ) : ℂ :=
  if hi : i < n+1 then
    χ (algebraMap O F π)^(n-i) * sectionWeight π (standardSection π χ ⟨i,hi⟩) 1 (resym e S)
  else 0

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [Fintype K] [DecidableEq K] (hp : Irreducible π) (ht : IsUnit (2:O)) (hχ : TameQuadratic π χ)

include hp ht hχ

omit [Fintype K] in
theorem kernel_pivot : PivotFamily (symbol e χ) (kernel e χ) where
  zero := by simp [symbol]
  mul x y := by rw [symbol,map_mul,hχ.residue_mul hp]; rfl
  sq x hx := by
    unfold symbol
    have he := (map_ne_zero_iff e e.injective).mpr hx
    obtain ⟨a,ha⟩ := residue_surjective π 1 (e x)
    rw [← ha] at he ⊢
    rw [hχ.residue_apply hp (unit_of_first_ne hp he)]
    exact hχ.2.2.1 a (unit_of_first_ne hp he)
  empty Y T := by
    have he (X : Sym 0 F) : X = ⟨diagonal 0,isSymm_diagonal _⟩ :=
      Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
    rw [kernel,sectionWeight,he (fractionSym F π 1 _),generator_diag hp hχ _ _ 0 le_rfl (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)]
    simp [hχ.one]
  inv Y n g hg S := by
    have he : resym e (congruence g S) =
        congruence (e.toRingHom.mapMatrix g) (resym e S) := by
      apply Subtype.ext
      simp only [resym,congruence,map_mul]
      rfl
    rw [kernel,he,GunjiRank.generator_congr hp hχ _ _ _ (hg.map e.toRingHom.mapMatrix)]
    rfl
  border Y n x S := by
    have he : resym e (Local.border x 0 S) =
        Local.border (e x) 0 (resym e S) := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [resym]
    rw [kernel,he,generator_weight hp ht hχ,kernel]
    by_cases hx : x = 0
    · simp [hx]
    have hx' := (map_ne_zero_iff e e.injective).mpr hx
    have hπ := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
    rw [ite_eq_right hx',ite_eq_right hx,symbol,tameResidue,ite_eq_right hx',
      pivotValue,pow_one,hχ.1,hχ.map_inv hπ]
    field_simp [hχ.nonzero hπ]

omit [Fintype K] [DecidableEq K] in
theorem kernel_support (n : ℕ) (S : Sym n K) :
    ∃ j ≤ n, ∃ c : ℂ, (∀ i, value e χ n S i = if j = i then c else 0) ∧
      ∀ Y, kernel e χ Y n S = Y^(n-j) * c := by
  obtain ⟨j,c,_,hc,hY,_⟩ := GunjiRank.weights hp ht hχ (resym e S)
  refine ⟨j.val,by omega,χ (algebraMap O F π)^(n-j.val)*c,?_,?_⟩
  · intro i
    by_cases hi : j.val = i
    · subst i
      rw [value,dite_eq_left j.isLt,hc]; simp
    by_cases hh : i < n+1
    · simp [value,hh,hc,Fin.ext_iff,hi]
    simp [value,hh,hi]
  intro Y
  rw [kernel,hY,mul_pow]
  ring

omit ht [IsFractionRing O F] [DecidableEq K] in
theorem symbol_sum : ∑ x, symbol e χ x = 0 := by
  let := Fintype.ofEquiv K e.toEquiv
  exact (Equiv.sum_comp e.toEquiv (tameResidue π χ)).trans (hχ.residue_sum hp)

omit ht [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] [Fintype K] [DecidableEq K] in
theorem symbol_neg : symbol e χ (-1) = χ (-1) := by
  rw [symbol,map_neg,map_one,← map_one (residue π 1),← map_neg,hχ.residue_apply hp
    (isUnit_one.neg),map_neg,map_one]

end RamifiedSiegelSeries.GlobalHecke
