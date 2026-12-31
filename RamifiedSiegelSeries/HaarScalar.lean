module

public import RamifiedSiegelSeries.HaarJacobian
public import RamifiedSiegelSeries.HaarDilation

/-!
# Scalar congruences over a discrete valuation ring

With `m(x) = |x|⁻¹` the pushforward by congruence with a scalar matrix
has factor `m(x)^(n*(n+1))`. Indeed `π I` multiplies every independent
entry by `π²`, giving the fractional lattice of depth two as the
preimage of the unit lattice.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix MeasureTheory

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O} {m : F → ℝ}

/-- Normalized inverse absolute value. Only nonzero arguments occur
in the transformation laws. -/
def InverseNorm (π : O) (m : F → ℝ) : Prop :=
  (∀ x y, m (x*y) = m x * m y) ∧
  (∀ a : O, IsUnit a → m (algebraMap O F a) = 1) ∧
  m (algebraMap O F π) = Nat.card (Level π 1)

theorem InverseNorm.one (hm : InverseNorm π m) : m 1 = 1 := by
  simpa using hm.2.1 1 isUnit_one

theorem InverseNorm.map_pow (hm : InverseNorm π m) (x : F) (r : ℕ) :
    m (x^r) = m x^r := by
  induction r with
  | zero => rw [pow_zero, pow_zero, hm.one]
  | succ r ih => rw [pow_succ, pow_succ, hm.1, ih]

theorem congruenceCoords_scalar (a : F) (y : Sym2 (Fin n) → F) (i : Sym2 (Fin n)) :
    congruenceCoords (scalar (Fin n) a) y i = a^2 * y i := by
  induction i using Sym2.inductionOn with
  | mk i j =>
    rw [congruenceCoords_apply, scalar_apply, (isSymm_diagonal _).eq, mul_diagonal, diagonal_mul]
    change a * y s(i,j) * a = _
    ring

variable [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O] [Finite (Level π 1)]

omit [IsFractionRing O F] in
theorem InverseNorm.integral_pos (hp : Irreducible π) (hm : InverseNorm π m)
    {a : O} (ha : a ≠ 0) : 0 < m (algebraMap O F a) := by
  obtain ⟨r,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hp
  rw [map_mul, hm.1, hm.2.1 _ u.isUnit, one_mul, _root_.map_pow (algebraMap O F), hm.map_pow, hm.2.2]
  exact pow_pos (by exact_mod_cast Nat.card_pos) r

theorem InverseNorm.pos (hp : Irreducible π) (hm : InverseNorm π m)
    {x : F} (hx : x ≠ 0) : 0 < m x := by
  obtain ⟨a,b,hb,hx'⟩ := IsFractionRing.div_surjective O x
  have hb' := nonZeroDivisors.ne_zero hb
  have h : x * algebraMap O F b = algebraMap O F a := by
    rw [← hx', div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hb')]
  have ha : a ≠ 0 := fun he => hx (by rw [← hx', he, map_zero, zero_div])
  have ht := hm.integral_pos hp ha
  rw [← h, hm.1] at ht
  exact pos_of_mul_pos_left ht (hm.integral_pos hp hb').le

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul F]
  {μ : Measure (Sym2 (Fin n) → F)} [μ.IsAddLeftInvariant] [SigmaFinite μ]

omit [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O] [Finite (Level π 1)] in
theorem congJac_unit_scalar (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (u : Oˣ) :
    congJac O μ (scalar (Fin n) (algebraMap O F (u : O))) = 1 := by
  let v := u^2
  have h : congruenceCoords (scalar (Fin n) (algebraMap O F (u : O))) =
      ⇑(dilate _ (v.isUnit.map (algebraMap O F)).ne_zero) := by
    ext y i
    rw [congruenceCoords_scalar, dilate_apply]
    simp only [v, Units.val_pow_eq_pow_val, map_pow]
  rw [congJac, h, map_unit_dilate hl hv, Measure.real, hv, ENNReal.toReal_one]

omit [IsDiscreteValuationRing O] [SigmaFinite μ] in
theorem congJac_uniformizer (hp : Irreducible π) (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) :
    congJac O μ (scalar (Fin n) (algebraMap O F π)) =
      (Nat.card (Level π 1) : ℝ) ^ (n*(n+1)) := by
  let := @Fintype.ofFinite (Level π 2) (level_finite hp.ne_zero 2)
  have h : congruenceCoords (scalar (Fin n) (algebraMap O F π)) ⁻¹' haarLattice O F n =
      haarBall F π 2 n := by
    ext y
    refine forall_congr' fun i => ?_
    rw [congruenceCoords_scalar]
  rw [congJac, Measure.real, Measure.map_apply (measurable_congruenceCoords _) hl, h,
    haarBall_volume (IsFractionRing.injective O F) hp.ne_zero hl hv,
    ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_pow, ← pow_mul,
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)]

theorem congJac_integral_scalar (hp : Irreducible π) (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hm : InverseNorm π m) {a : O} (ha : a ≠ 0) :
    congJac O μ (scalar (Fin n) (algebraMap O F a)) = m (algebraMap O F a) ^ (n*(n+1)) := by
  obtain ⟨r,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hp
  have hu := (u.isUnit.map (algebraMap O F)).map (scalar (Fin n))
  have hp' := (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero)).map (scalar (Fin n))
  rw [map_mul, map_mul, map_pow, map_pow, congJac_mul hv hu (hp'.pow r),
    congJac_unit_scalar hl hv u, one_mul, congJac_pow hv hp', congJac_uniformizer hp hl hv,
    hm.1, hm.2.1 _ u.isUnit, one_mul, hm.map_pow, hm.2.2,
    ← pow_mul, ← pow_mul, Nat.mul_comm r]

theorem congJac_scalar (hp : Irreducible π) (hl : MeasurableSet (haarLattice O F n))
    (hv : μ (haarLattice O F n) = 1) (hm : InverseNorm π m) {x : F} (hx : x ≠ 0) :
    congJac O μ (scalar (Fin n) x) = m x ^ (n*(n+1)) := by
  obtain ⟨a,b,hb,hx'⟩ := IsFractionRing.div_surjective O x
  have hb' := nonZeroDivisors.ne_zero hb
  have hbF := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hb'
  have h : x * algebraMap O F b = algebraMap O F a := by rw [← hx', div_mul_cancel₀ _ hbF]
  have ha : a ≠ 0 := fun he => hx (by rw [← hx', he, map_zero, zero_div])
  have he := congJac_integral_scalar hp hl hv hm ha
  rw [← h, map_mul, congJac_mul hv ((isUnit_iff_ne_zero.mpr hx).map _)
    ((isUnit_iff_ne_zero.mpr hbF).map _), congJac_integral_scalar hp hl hv hm hb',
    hm.1, mul_pow] at he
  exact mul_right_cancel₀ (pow_ne_zero _ (hm.integral_pos hp hb').ne') he

end RamifiedSiegelSeries.Local
