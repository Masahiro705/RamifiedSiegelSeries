module

public import RamifiedSiegelSeries.OffBall
public import RamifiedSiegelSeries.SectionProduct

/-! # Denominators and translation in the symmetric space -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local

variable {n d r : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}

/-- Fractional lattice membership of an actual symmetric matrix. -/
def InBall (π : O) (r : ℕ) (Z : Sym n F) : Prop :=
  ∃ A : Sym n O, Z = fractionSym F π r A

theorem exists_inBall (hp : algebraMap O F π ≠ 0)
    (hden : ∀ x : F, ∃ k : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ k * x)
    (Z : Sym n F) (d : ℕ) : ∃ r, d ≤ r ∧ InBall π r Z := by
  classical
  let z := fun ij : Fin n × Fin n => Z.val ij.1 ij.2
  choose k a ha using fun ij => hden (z ij)
  let r := max d (Finset.univ.sup k)
  have h (ij : Fin n × Fin n) : ∃ b : O,
      algebraMap O F b = algebraMap O F π ^ r * z ij := by
    have hr : k ij ≤ r :=
      (Finset.le_sup (f := k) (Finset.mem_univ ij)).trans (le_max_right _ _)
    refine ⟨π^(r-k ij) * a ij, ?_⟩
    rw [map_mul, map_pow, ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr]
  have ex (v : F) : ∃ a : O, (∃ ij, z ij = v) →
      algebraMap O F a = algebraMap O F π ^ r * v := by
    by_cases hv : ∃ ij, z ij = v
    · obtain ⟨ij, rfl⟩ := hv
      exact (h ij).imp fun _ hb _ => hb
    · exact ⟨0, fun he => (hv he).elim⟩
  choose g hg using ex
  refine ⟨r, le_max_left _ _, ⟨Z.val.map g, Z.property.map g⟩,
    Subtype.ext (Matrix.ext fun i j => ?_)⟩
  change Z.val i j = (algebraMap O F π ^ r)⁻¹ * algebraMap O F (g (Z.val i j))
  rw [hg _ ⟨(i,j), rfl⟩, inv_mul_cancel_left₀ (pow_ne_zero _ hp)]

theorem lower_fraction [IsDomain O] (hp : algebraMap O F π ≠ 0)
    (A : Sym n O) (h : ∀ i j, residue π (r+1) π ∣ (reduceSym π (r+1) A).val i j) :
    InBall π r (fractionSym F π (r+1) A) := by
  have hπ : π ≠ 0 := fun he => hp (by rw [he, map_zero])
  have hd (i j) : π ∣ A.val i j := by
    obtain ⟨a,ha⟩ := h i j
    obtain ⟨b,rfl⟩ := residue_surjective π (r+1) a
    rw [reduceSym_apply, ← map_mul, residue_eq_iff] at ha
    exact (dvd_sub_left (dvd_mul_right π b)).mp
      ((dvd_pow_self π (Nat.succ_ne_zero r)).trans ha)
  choose b hb using hd
  have hs : (Matrix.of b).IsSymm := by
    refine Matrix.IsSymm.ext fun i j => mul_left_cancel₀ hπ ?_
    change π * b j i = π * b i j
    rw [← hb, ← hb, A.property.apply]
  refine ⟨⟨Matrix.of b,hs⟩, Subtype.ext (Matrix.ext fun i j => ?_)⟩
  simp only [fractionSym_apply, Matrix.of_apply, hb i j, map_mul, pow_succ', mul_inv_rev,
    mul_assoc, inv_mul_cancel_left₀ hp]

theorem exact_denominator [IsDomain O] (hp : algebraMap O F π ≠ 0)
    (hden : ∀ x : F, ∃ k : ℕ, ∃ a : O, algebraMap O F a = algebraMap O F π ^ k * x)
    {Z : Sym n F} (hZ : ¬ InBall π d Z) :
    ∃ r, d < r ∧ ∃ A : Sym n O, Z = fractionSym F π r A ∧
      ∃ i j, ¬ residue π r π ∣ (reduceSym π r A).val i j := by
  classical
  have H := exists_inBall hp hden Z d
  generalize hr : Nat.find H = r
  have hs := hr ▸ Nat.find_spec H
  have hlt : d < r := lt_of_le_of_ne hs.1 (by rintro rfl; exact hZ hs.2)
  obtain ⟨_, A, hA⟩ := hs
  refine ⟨r, hlt, A, hA, ?_⟩
  by_contra! hall
  cases r with
  | zero => omega
  | succ r =>
    have hsmall : d ≤ r ∧ InBall π r Z :=
      ⟨by omega, hA.symm ▸ lower_fraction hp A hall⟩
    exact Nat.find_min H (show r < Nat.find H by omega) hsmall

/-- The numerator of X − Z at the larger denominator. -/
def translateNumerator (π : O) (r d : ℕ) (A B : Sym n O) : Sym n O :=
  ⟨π^(r-d) • B.val - A.val, (B.property.smul _).sub A.property⟩

theorem translated_fraction (hp : algebraMap O F π ≠ 0) (hr : d ≤ r) (A B : Sym n O) :
    symSub (fractionSym F π d B) (fractionSym F π r A) =
      fractionSym F π r (translateNumerator π r d A B) := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  simp only [symSub_val, Matrix.sub_apply, fractionSym_apply, translateNumerator,
    Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, map_pow, mul_sub]
  congr 1
  rw [← mul_assoc, pow_sub₀ _ hp hr, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]

theorem translated_residue (π : O) (hr : d ≤ r) (A B : Sym n O) :
    reduceSym π r (translateNumerator π r d A B) =
    shiftLevel hr (reduceSym π r ⟨-A.val,A.property.neg⟩) (reduceSym π d B) := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  simp only [reduceSym_apply, translateNumerator, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    shiftLevel_apply, Matrix.neg_apply, scaleLevel_residue, map_sub, map_neg]
  rw [sub_eq_add_neg,
    add_comm]

end RamifiedSiegelSeries.Local
