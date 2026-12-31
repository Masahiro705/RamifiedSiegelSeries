module

public import RamifiedSiegelSeries.GlobalHeckeSection

/-! # The signed and unsigned multiplicities of each nullity -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Matrix Local Finset
open scoped Classical

variable {K O F : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CommRing O] [Field F] [Algebra O F] {π : O} (e : K ≃+* Level π 1)
    {n : ℕ} {χ : F → ℂ}

omit [DecidableEq K] in
theorem good_card : Gunji.Good (Fintype.card K : ℂ) := by
  have hh : (1:ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  simpa using Gunji.good_of_real hh

omit [Fintype K] in
theorem PivotFamily.square {φ : K → ℂ} {W : ℂ → (n : ℕ) → Sym n K → ℂ}
    (h : PivotFamily φ W) :
    PivotFamily (fun x => φ x ^ 2) (fun Y n S => W Y n S * W 1 n S) where
  zero := by simp [h.zero]
  mul _ _ := by rw [h.mul,mul_pow]
  sq x hx := by simp [h.sq x hx]
  empty _ _ := by simp [h.empty]
  inv Y n g hg T := by rw [h.inv _ _ _ hg,h.inv _ _ _ hg]
  border Y n x T := by
    simp only [h.border]
    split <;> ring

theorem PivotFamily.square_sum {φ : K → ℂ} {W : ℂ → (n : ℕ) → Sym n K → ℂ}
    (h : PivotFamily φ W) :
    ∑ x, φ x ^ 2 = Fintype.card K - (1:ℂ) := by
  have he (x : K) : φ x ^ 2 = 1 - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0 <;> simp [hx,h.zero,h.sq]
  simp [he,sum_sub_distrib]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    (hp : Irreducible π) (ht : IsUnit (2:O)) (hχ : TameQuadratic π χ)

include hp ht hχ in
theorem signed_count (i : Fin (n+1)) :
    χ (algebraMap O F π)^(n-i.val) *
      (∑ S : Sym n K, sectionWeight π (standardSection π χ i) 1 (resym e S)) =
    Gunji.Signed.weight (Fintype.card K) (χ (-1)) n i.val := by
  have h := kernel_pivot e hp ht hχ
  have h2 := ((ht.map (residue π 1)).map e.symm).ne_zero
  simp only [map_ofNat] at h2
  have hw := signed_law (good_card (K := K)) (χ (-1))
  rw [← symbol_sum e hp hχ,← symbol_neg e hp hχ] at hw
  rw [← symbol_neg e hp hχ,← h.stratum h2 hw (value e χ) (kernel_support e hp ht hχ) (show i.val ≤ n by omega)]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [value,dite_eq_left i.isLt]

def nullStratum (n : ℕ) (S : Sym n K) (i : ℕ) : ℂ :=
  if i ≤ n ∧ GunjiRank (resym e S) (n-i) then 1 else 0

include hp ht in
theorem unsigned_count (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]
    (i : Fin (n+1)) :
    (∑ S : Sym n K, nullStratum e n S i.val) =
    Gunji.Trivial.weight (Fintype.card K) n i.val := by
  let := Fintype.ofEquiv K e.toEquiv
  obtain ⟨ω,hω,hsq,hπ⟩ := exists_tameQuadratic F hp ht
  have h := kernel_pivot e hp ht hω
  have h2 := ((ht.map (residue π 1)).map e.symm).ne_zero
  simp only [map_ofNat] at h2
  have hw := trivial_law (good_card (K := K))
  rw [← h.square_sum,← h.sq (-1) (neg_ne_zero.mpr one_ne_zero)] at hw
  refine h.square.stratum h2 hw (nullStratum e) ?_ (by omega)
  intro m T
  obtain ⟨j,c,hc,hf,hy,hr⟩ := GunjiRank.weights hp ht hω (resym e T)
  have hc' : c^2 = 1 := by
    have hw' := hf j
    rw [ite_eq_left rfl,sectionWeight] at hw'
    obtain ⟨s,z,hz,H⟩ := openCell_coordinates hp ht (fractionSym F π 1 (symRep π 1 (resym e T)))
    rw [H _ _ hω (standardSection_tame hp hω j).1,weylValue,
      (standardSection_tame hp hω j).weyl_apply hp s] at hw'
    split at hw'
    · rw [mul_one] at hw'
      rw [← hw',hsq _ hz]
    exact (hc (by simpa using hw'.symm)).elim
  refine ⟨j.val,by omega,1,fun i => ?_,fun Y => ?_⟩
  · simp only [nullStratum,hr]
    split_ifs <;> first | rfl | omega
  dsimp only [kernel]
  rw [hπ,one_mul,one_mul,hy,hy,one_pow,one_mul,mul_assoc,← sq,hc']

end RamifiedSiegelSeries.GlobalHecke
