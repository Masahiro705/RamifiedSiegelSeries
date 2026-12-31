module

public import RamifiedSiegelSeries.OpenCell
public import RamifiedSiegelSeries.SectionDual

/-!
# Denominator exponents of open-cell coordinates

The inverse of every nonintegral pivot is divisible by the uniformizer,
and the original denominator bound still applies after integral
congruence. Thus a product of l pivots has pole order between l and r l.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset

variable {n l r : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]

theorem pivot_denominator (hp : Irreducible π) {x : F}
    (hx : x ∉ Set.range (algebraMap O F)) (hb : Elim.bounded π r x) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧ ∃ u : Oˣ, x * algebraMap O F π ^ k = algebraMap O F (u : O) := by
  have hn : x ≠ 0 := fun h => hx ⟨0, (map_zero _).trans h.symm⟩
  obtain ⟨a, hd, ha⟩ := inv_in_maximal hp hx
  have hna : a ≠ 0 := fun h => inv_ne_zero hn (ha.symm.trans (h ▸ map_zero _))
  obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hna hp
  have e : x * algebraMap O F π ^ k = algebraMap O F (u : O) := by
    rw [← map_pow, ← hu, map_mul, ha, mul_inv_cancel_left₀ hn]
  refine ⟨k, ?_, ?_, u, e⟩
  · apply (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp
    rw [pow_one, ← hu]
    exact dvd_mul_of_dvd_left hd _
  · obtain ⟨b,hb⟩ := hb
    have hprod : π ^ r = a*b := by
      apply IsFractionRing.injective O F
      rw [map_pow, map_mul, hb, ha, mul_comm _ x, inv_mul_cancel_left₀ hn]
    apply (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp
    rw [hprod, ← hu]
    exact mul_dvd_mul_left _ u.isUnit.dvd

theorem product_denominator (hp : Irreducible π) (v : Fin n → F) (s : Finset (Fin n))
    (hv : ∀ i ∈ s, v i ∉ Set.range (algebraMap O F))
    (hb : ∀ i ∈ s, Elim.bounded π r (v i)) :
    ∃ k : ℕ, s.card ≤ k ∧ k ≤ r*s.card ∧ ∃ u : Oˣ,
      (∏ i ∈ s, v i) * algebraMap O F π ^ k = algebraMap O F (u : O) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, 1, by simp⟩
  | @insert i s hi ih =>
    have hs (j : Fin n) (hj : j ∈ s) : j ∈ insert i s := mem_insert_of_mem hj
    obtain ⟨k, hk, hk', u, hu⟩ := ih (fun j hj => hv _ (hs j hj)) (fun j hj => hb _ (hs j hj))
    obtain ⟨m, hm, hm', w, hw⟩ := pivot_denominator hp
      (hv i (mem_insert_self _ _)) (hb i (mem_insert_self _ _))
    rw [card_insert_of_notMem hi, Nat.mul_succ]
    refine ⟨m+k, by omega, by omega, w*u, ?_⟩
    rw [prod_insert hi, pow_add, mul_mul_mul_comm, hw, hu, Units.val_mul, map_mul]

theorem diagonal_denominator (hp : Irreducible π) (hl : l ≤ n) (v : Fin n → F)
    (hv : ∀ i : Fin n, i.val < l → v i ∉ Set.range (algebraMap O F))
    (hb : ∀ i, Elim.bounded π r (v i)) :
    ∃ k : ℕ, l ≤ k ∧ k ≤ r*l ∧ ∃ u : Oˣ,
      (∏ i : Fin n, if i.val < l then v i else 1) * algebraMap O F π ^ k =
        algebraMap O F (u : O) := by
  let s := Finset.univ.filter (fun i : Fin n => i.val < l)
  have hs : s.card = l := by
    refine Eq.trans ?_ (Fintype.card_fin l)
    refine Finset.card_bij (fun i hi => (⟨i.val,(mem_filter.mp hi).2⟩ : Fin l))
      (fun i _ => mem_univ _) (fun i _ j _ h => Fin.ext (congrArg (@Fin.val l) h)) ?_
    exact fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hl⟩,
      mem_filter.mpr ⟨mem_univ _,j.isLt⟩, rfl⟩
  have h := product_denominator hp v s (fun i hi => hv i (mem_filter.mp hi).2) (fun i _ => hb i)
  rw [hs] at h
  rw [← Finset.prod_filter]
  exact h

theorem openCell_denominator (hp : Irreducible π) (ht : IsUnit (2:O))
    (r : ℕ) (Y : Sym n O) :
    ∃ (t : Fin (n+1)) (k : ℕ) (u : Oˣ), n - t.val ≤ k ∧ k ≤ r * (n - t.val) ∧
      ∀ (χ : F → ℂ) (f : Block n F → ℂ), TameQuadratic π χ →
        RamifiedSection π 1 χ f → f (bigCell (fractionSym F π r Y)) =
          χ (algebraMap O F (u : O)) * ((χ (algebraMap O F π))⁻¹)^k * weylValue O f t := by
  obtain ⟨g,l,v,A,hg,hl,hv,hz,he⟩ := Elim.diagonal_reduction hp ht (fractionSym F π r Y)
  have hn : algebraMap O F π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  have hb (i : Fin n) : Elim.bounded π r (v i) := by
    have e := congrArg (fun B => B i i) he
    rw [← fractionSym_congruence, fractionSym_apply, Matrix.add_apply, diagonal_apply_eq,
      Matrix.map_apply] at e
    refine ⟨(congruence g Y).val i i - π^r * A.val i i, ?_⟩
    rw [← sub_eq_iff_eq_add] at e
    rw [map_sub, map_mul, map_pow]
    rw [← e, mul_sub, mul_inv_cancel_left₀ (pow_ne_zero _ hn)]
  obtain ⟨k,hk,hk',u,hu⟩ := diagonal_denominator hp hl v hv hb
  refine ⟨⟨n-l,by omega⟩, k, u, by simpa [Nat.sub_sub_self hl] using hk, by simpa [Nat.sub_sub_self hl] using hk', ?_⟩
  intro χ f hχ hf
  rw [← hf.integral_congruence hχ g hg (fractionSym F π r Y),
      ← bigCell_mul_unipotent ⟨diagonal v, isSymm_diagonal v⟩ (integralSym F A) _ he,
      hf.toSiegel.mul_unipotent, hf.diagonal_cell hp l hl v hv hz, ← hu, hχ.1,
      hχ.map_pow, inv_pow, mul_inv_cancel_right₀]
  · rfl
  · have hc : χ (algebraMap O F π) ≠ 0 := by
      have h := congrArg χ (mul_inv_cancel₀ hn)
      rw [hχ.1, hχ.one] at h
      exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)
    exact pow_ne_zero _ hc

end RamifiedSiegelSeries.Local
