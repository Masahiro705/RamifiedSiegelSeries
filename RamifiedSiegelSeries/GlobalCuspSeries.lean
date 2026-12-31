module

public import RamifiedSiegelSeries.GlobalGroup
public import RamifiedSiegelSeries.GlobalPluckerWeight
public import RamifiedSiegelSeries.GlobalHeckePadic

/-!
# Oriented Eisenstein sums with a local section at the prime p

The coefficient is the value of a standard section on an integral
representative. It is independent of the choice for a fixed orientation.
We use the real group model, with a spherical factor at infinity.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Local Complex

variable {n : ℕ} {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {π : O} {χ : F → ℂ} {s : ℂ}

def liftFrame (v : oriented n) : Sp n ℤ := v.property.choose

theorem liftFrame_spec (v : oriented n) : plucker (liftFrame v) = v.val :=
  v.property.choose_spec

def finitePart (f : Block n F → ℂ) (v : oriented n) : ℂ :=
  f ((Int.castRingHom F).mapMatrix (liftFrame v).val)

/-- Global summation with one distinguished finite place. -/
def globalize (f : Block n F → ℂ) (g : Sp n ℝ) (s : ℂ) :=
  (n.factorial:ℂ)^s / 2 * weighted (finitePart f) (metric g) s

def cusp (π : O) (χ : F → ℂ) (i : Fin (n+1)) := globalize (standardSection π χ i)

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    (hp : Irreducible π) (hm : UnitParameter O χ)
    (hn : ∀ t : O, π ∣ t-1 → χ (algebraMap O F t) = 1)
    (hq : ∀ t : O, IsUnit t → (χ (algebraMap O F t))^2 = 1)
    (i : Fin (n+1)) (g : Sp n ℝ)

include hp hm hn hq

theorem finitePart_eval (δ : Sp n ℤ) :
    finitePart (standardSection π χ i) ⟨plucker δ,δ,rfl⟩ = weight π χ i δ :=
  weight_eq hp hm hn hq _ (liftFrame_spec _)

theorem finitePart_bound (v : oriented n) :
    ‖finitePart (standardSection π χ i) v‖ ≤ 1 := weight_norm hp hm hn hq i (liftFrame v)

theorem cusp_summable (hs : s ∈ domain n) :
    Summable (fun v : oriented n =>
      finitePart (standardSection π χ i) v * summand (metric g) s v.val) :=
  summable_weighted _ (finitePart_bound hp hm hn hq i) (metric_pos g) hs

theorem cusp_diff : DifferentiableOn ℂ (cusp π χ i g) (domain n) := by
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  exact ((differentiable_id.const_cpow (.inl hf)).div_const _).differentiableOn.mul
    (differentiableOn_weighted _ (finitePart_bound hp hm hn hq i) (metric_pos g))

theorem cusp_left {p : ℕ} (hπ : (p:O) = π) {γ : Sp n ℤ} (hγ : GlobalHecke.Gamma p γ.val)
    (s : ℂ) :
    χ (γ.val.toBlocks₂₂.det : F) * cusp π χ i (realSp γ * g) s = cusp π χ i g s := by
  unfold cusp globalize weighted
  rw [← (moveEquiv γ).tsum_eq (fun v => finitePart (standardSection π χ i) v *
    summand (metric g) s v.val),mul_left_comm,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro v
  rw [summand,summand,metric_translate,← mul_assoc]
  congr 1
  obtain ⟨_,δ,rfl⟩ := v
  change _ = finitePart _ (move γ _)
  rw [move_plucker,finitePart_eval hp hm hn hq,finitePart_eval hp hm hn hq,
    weight_right hp hm hn hq i δ hπ hγ]

omit hp hm hn hq [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F] in
theorem cusp_right (k : Sp n ℝ) (hk : k.val*k.valᵀ = 1) (s : ℂ) :
    cusp π χ i (g*k) s = cusp π χ i g s := by
  unfold cusp globalize
  rw [metric_orthogonal g k hk]

end RamifiedSiegelSeries.Spherical
