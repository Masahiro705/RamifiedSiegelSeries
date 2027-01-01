module
public import RamifiedSiegelSeries.ModuleGeneration
import Mathlib.Tactic.Ring

/-! # Explicit basis in the uncentered parameter
The inner polynomial variable is T, the outer variable is Y.
Indices are Y-degrees, hence reverse standard-section order.
-/
@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule.Explicit
open Polynomial Finset Module

abbrev ParamRing := Polynomial ℂ
abbrev Bivar := Polynomial ParamRing
abbrev Idx (n : ℕ) := Fin (n+1)

def Q (z ε : ℂ) (j : ℕ) : ℂ[X] := X^(j%2) * rankFactor z ε (j/2)
def liftQ (z ε : ℂ) (j : ℕ) : Bivar := (Q z ε j).map C
def walls (n j : ℕ) := (range n).filter fun r => j < 2*r ∧ 2*r < n
def factor (z : ℂ) (r : ℕ) : ParamRing := X^2 - C (((z^r)⁻¹)^2)
def W (z : ℂ) (n j : ℕ) : ParamRing := ∏ r ∈ walls n j, factor z r
def weight (z : ℂ) (n j : ℕ) : ParamRing := X^j * W z n j
def b (z ε : ℂ) (n : ℕ) (i : Idx n) : Bivar := weight z n i • liftQ z ε i

variable {z ε : ℂ} {n j r : ℕ}

theorem mem_walls : r ∈ walls n j ↔ j < 2*r ∧ 2*r < n := by
  simp only [walls,mem_filter,mem_range]
  omega

theorem rank_monic (z ε : ℂ) (r : ℕ) : (rankFactor z ε r).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_pow_sub_C _ (by decide)

theorem rank_deg (z ε : ℂ) (r : ℕ) : (rankFactor z ε r).natDegree = 2*r := by
  unfold rankFactor
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_pow_sub_C _ (by decide))]
  simp only [natDegree_X_pow_sub_C,sum_const,card_range,smul_eq_mul,Nat.mul_comm]

theorem Q_monic (z ε : ℂ) (j : ℕ) : (Q z ε j).Monic :=
  (monic_X_pow _).mul (rank_monic _ _ _)

theorem Q_deg (z ε : ℂ) (j : ℕ) : (Q z ε j).natDegree = j := by
  unfold Q
  rw [(monic_X_pow _).natDegree_mul (rank_monic _ _ _), natDegree_X_pow,rank_deg]
  omega

theorem lift_deg (z ε : ℂ) (j : ℕ) : (liftQ z ε j).natDegree = j := by
  rw [liftQ,natDegree_map,Q_deg]

theorem lift_coeff (z ε : ℂ) (j : ℕ) : (liftQ z ε j).coeff j = 1 := by
  simpa only [lift_deg] using (show (liftQ z ε j).Monic from (Q_monic z ε j).map C).coeff_natDegree

theorem weight_monic (z : ℂ) (n j : ℕ) : (weight z n j).Monic :=
  (monic_X_pow _).mul (monic_prod_of_monic _ _ fun _ _ => monic_X_pow_sub_C _ (by decide))

theorem W_dvd (z : ℂ) (n : ℕ) {i j : ℕ} (h : i ≤ j) : W z n j ∣ W z n i := by
  apply prod_dvd_prod_of_subset
  intro r hr
  exact mem_walls.mpr ⟨lt_of_le_of_lt h (mem_walls.mp hr).1,(mem_walls.mp hr).2⟩

theorem origin_coprime (hz : z ≠ 0) (k n j : ℕ) : IsCoprime (X^k) (W z n j) := by
  apply IsCoprime.pow_left
  apply IsCoprime.prod_right
  intro r _
  let c := ((z^r)⁻¹)^2
  have hc : c ≠ 0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hz))
  refine ⟨C c⁻¹ * X, -C c⁻¹, ?_⟩
  change _ + _ * (X^2 - C c) = _
  calc
    _ = C c⁻¹ * C c := by ring
    _ = 1 := by rw [← map_mul,inv_mul_cancel₀ hc,map_one]

theorem distinct (hi : Function.Injective (fun i : ℕ => z^i)) :
    Function.Injective (fun i : ℕ => ((z^i)⁻¹)^2) := by
  intro i j he
  simp only [inv_pow,inv_inj,← pow_mul] at he
  have := hi he
  omega

private theorem coprime_factor (hi : Function.Injective (fun i : ℕ => z^i))
    {i j : ℕ} (hne : i ≠ j) : IsCoprime (factor z i) (factor z j) := by
  let c := ((z^j)⁻¹)^2 - ((z^i)⁻¹)^2
  have hc : c ≠ 0 := sub_ne_zero.mpr ((distinct hi).ne hne.symm)
  refine ⟨C c⁻¹, -C c⁻¹, ?_⟩
  calc
    _ = C c⁻¹ * C c := by unfold factor; dsimp [c]; rw [map_sub]; ring
    _ = 1 := by rw [← map_mul,inv_mul_cancel₀ hc,map_one]

theorem factor_dvd (hz : z ≠ 0) {a : ParamRing} (hp : a.eval ((z^r)⁻¹) = 0)
    (hm : a.eval (-(z^r)⁻¹) = 0) : factor z r ∣ a := by
  let u := (z^r)⁻¹
  have hu : u ≠ 0 := inv_ne_zero (pow_ne_zero _ hz)
  have hd : u ≠ -u := fun he => hu (CharZero.neg_eq_self_iff.mp he.symm)
  rw [show factor z r = (X - C u) * (X - C (-u)) by
    change X^2 - C (u^2) = _; rw [map_pow,map_neg]; ring]
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hd).isUnit).mul_dvd
    (dvd_iff_isRoot.mpr hp) (dvd_iff_isRoot.mpr hm)

theorem top_dvd (hz : z ≠ 0) (hi : Function.Injective (fun i : ℕ => z^i))
    {p : Bivar} (hp : Criterion z ε n p) (hj : j ≤ n) (hd : p.natDegree ≤ j) :
    weight z n j ∣ p.coeff j := by
  apply (origin_coprime hz j n j).mul_dvd (hp.2.1 j hj)
  apply Finset.prod_dvd_of_coprime
  · exact fun _ _ _ _ h => coprime_factor hi h
  intro r hr
  obtain ⟨hjr,hrn⟩ := mem_walls.mp hr
  have aux (x : ℂ) (h : rankFactor z ε r ∣ p.map (evalRingHom x)) :
      (p.coeff j).eval x = 0 := by
    have he : p.map (evalRingHom x) = 0 := by
      by_contra he
      have hh := (natDegree_le_of_dvd h he).trans (natDegree_map_le.trans hd)
      rw [rank_deg] at hh
      omega
    have e := congrArg (fun f : ℂ[X] => f.coeff j) he
    simpa only [coeff_map,coe_evalRingHom,coeff_zero] using e
  obtain ⟨h₁,h₂⟩ := hp.2.2 r (by omega) hrn
  exact factor_dvd hz (aux _ h₁) (aux _ h₂)

theorem lift_eval (z ε x : ℂ) (j : ℕ) :
    (liftQ z ε j).map (evalRingHom x) = Q z ε j := by
  ext k
  simp [liftQ,coeff_map]

theorem weighted_eval (z ε x : ℂ) (j : ℕ) (a : ParamRing) :
    (a • liftQ z ε j).map (evalRingHom x) = a.eval x • Q z ε j := by
  rw [smul_eq_C_mul,Polynomial.map_mul,Polynomial.map_C,lift_eval,smul_eq_C_mul]
  rfl

theorem b_criterion (z ε : ℂ) (n : ℕ) (i : Idx n) : Criterion z ε n (b z ε n i) := by
  refine ⟨(natDegree_smul_le _ _).trans (by rw [lift_deg]; exact Nat.le_of_lt_succ i.isLt),?_,?_⟩
  · intro k _
    rw [b,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
    by_cases h : k ≤ i.val
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X h) _) _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [lift_deg]; omega),mul_zero]
      exact dvd_zero _
  intro r hr hn
  have aux (x : ℂ) (hx : x^2 = ((z^r)⁻¹)^2) :
      rankFactor z ε r ∣ (b z ε n i).map (evalRingHom x) := by
    rw [b,weighted_eval,smul_eq_C_mul]
    by_cases h : i.val < 2*r
    · rw [weight,eval_mul,W,eval_prod,prod_eq_zero (mem_walls.mpr ⟨h,hn⟩)
        (by rw [factor,eval_sub,eval_pow,eval_X,eval_C,hx,sub_self]),mul_zero,map_zero,zero_mul]
      exact dvd_zero _
    · apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      exact prod_dvd_prod_of_subset _ _ _ (range_mono (by omega))
  exact ⟨aux _ rfl,aux _ (neg_sq _)⟩


/-- Triangular independence works over both coefficient rings. -/
theorem triangular {R : Type*} [CommRing R] [IsDomain R] (v : Idx n → Polynomial R)
    (hd : ∀ i, (v i).natDegree ≤ i.val) (hc : ∀ i, (v i).coeff i.val ≠ 0) :
    LinearIndependent R v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  by_contra hk
  let s := univ.filter fun i => g i ≠ 0
  have hs : s.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  let i := s.max' hs
  have hi : g i ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  have h := congrArg (fun p : Polynomial R => p.coeff i.val) hg
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,coeff_zero] at h
  rw [sum_eq_single i] at h
  · exact mul_ne_zero hi (hc i) h
  · intro j _ hji
    by_cases hj : g j = 0
    · rw [hj,zero_mul]
    have hj' : j ≤ i := s.le_max' _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
    rw [coeff_eq_zero_of_natDegree_lt ((hd j).trans_lt (Fin.lt_def.mp (lt_of_le_of_ne hj' hji))),
      mul_zero]
  · simp

theorem b_independent (z ε : ℂ) (n : ℕ) : LinearIndependent ParamRing (b z ε n) := by
  apply triangular
  · intro i
    exact (natDegree_smul_le _ _).trans (lift_deg _ _ _).le
  · intro i
    rw [b,AddMonoidAlgebra.coeff_smul_apply,lift_coeff,smul_eq_mul,mul_one]
    exact (weight_monic _ _ _).ne_zero

theorem Q_independent (z ε : ℂ) (n : ℕ) :
    LinearIndependent ℂ (fun i : Idx n => Q z ε i) := by
  apply triangular _ (fun i => (Q_deg _ _ _).le)
  intro i
  have h := (Q_monic z ε i).coeff_natDegree
  rw [Q_deg] at h
  exact h.trans_ne one_ne_zero

def frame (z ε : ℂ) (n : ℕ) (i : Idx n) : Bivar := liftQ z ε i

theorem frame_independent (z ε : ℂ) (n : ℕ) : LinearIndependent ParamRing (frame z ε n) := by
  apply triangular _ (fun i => (lift_deg _ _ _).le)
  intro i
  rw [lift_coeff]
  exact one_ne_zero

/-- Elimination by Y-degree, including the constant term. -/
private theorem eliminate (K : Submodule ParamRing Bivar) (v : Idx n → Bivar)
    (hdeg : ∀ p ∈ K, p.natDegree ≤ n) (hv : ∀ i, v i ∈ K)
    (hd : ∀ i, (v i).natDegree ≤ i.val)
    (hc : ∀ i p, p ∈ K → p.natDegree ≤ i.val → (v i).coeff i.val ∣ p.coeff i.val) :
    Submodule.span ParamRing (Set.range v) = K := by
  apply le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hv i))
  intro p hp
  suffices ∀ k : ℕ, ∀ f ∈ K, f.natDegree < k → f ∈ Submodule.span ParamRing (Set.range v) from
    this _ p hp (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro f _ h; omega
  | succ k ih =>
    intro f hf hk
    let i : Idx n := ⟨f.natDegree,Nat.lt_succ_of_le (hdeg f hf)⟩
    obtain ⟨a,ha⟩ := hc i f hf le_rfl
    let g := f - a • v i
    have hg : g ∈ K := K.sub_mem hf (K.smul_mem a (hv i))
    have h₁ : g.natDegree ≤ i.val :=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_smul_le _ _).trans (hd i)))
    have h₂ : g.coeff i.val = 0 := by
      unfold g; rw [coeff_sub,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,ha,mul_comm,sub_self]
    have hmem : g ∈ Submodule.span ParamRing (Set.range v) := by
      by_cases h : g = 0
      · rw [h]; exact Submodule.zero_mem _
      have hlt : g.natDegree < i.val := lt_of_le_of_ne h₁ (by
        intro he
        apply leadingCoeff_ne_zero.mpr h
        exact (congrArg g.coeff he).trans h₂)
      exact ih g hg (hlt.trans_le (Nat.le_of_lt_succ hk))
    simpa only [g,sub_add_cancel] using (Submodule.span ParamRing (Set.range v)).add_mem hmem
      ((Submodule.span ParamRing (Set.range v)).smul_mem a (Submodule.subset_span (Set.mem_range_self i)))

theorem frame_span (z ε : ℂ) (n : ℕ) :
    Submodule.span ParamRing (Set.range (frame z ε n)) = degreeLE ParamRing n := by
  apply eliminate
  · exact fun _ h => natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp h)
  · intro i
    rw [mem_degreeLE,← natDegree_le_iff_degree_le,frame,lift_deg]
    exact Nat.le_of_lt_succ i.isLt
  · exact fun _ => (lift_deg _ _ _).le
  · intro i p _ _
    rw [frame,lift_coeff]
    exact one_dvd _

theorem explicit_span (hz : z ≠ 0) (hi : Function.Injective (fun i : ℕ => z^i))
    (K : Submodule ParamRing Bivar) (hK : ∀ p, p ∈ K ↔ Criterion z ε n p) :
    Submodule.span ParamRing (Set.range (b z ε n)) = K := by
  apply eliminate
  · exact fun p hp => ((hK p).mp hp).1
  · exact fun i => (hK _).mpr (b_criterion _ _ _ _)
  · exact fun i => (natDegree_smul_le _ _).trans (lift_deg _ _ _).le
  · intro i p hp h
    rw [b,AddMonoidAlgebra.coeff_smul_apply,lift_coeff,smul_eq_mul,mul_one]
    exact top_dvd hz hi ((hK _).mp hp) (Nat.le_of_lt_succ i.isLt) h

end RamifiedSiegelSeries.Local.SiegelModule.Explicit

namespace RamifiedSiegelSeries.Local.SiegelModule.Datum
open Explicit Polynomial Module
variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsDomain O]
  [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} [Finite (Level π 1)]
  [MeasurableSpace F] [MeasurableAdd₂ F] (D : Datum π F)

abbrev seriesModule (n : ℕ) := Submodule.span ParamRing (D.generators n)

theorem basis_span (n : ℕ) :
    Submodule.span ParamRing (Set.range (b (q π) (D.ω (-1)) n)) = D.seriesModule n :=
  explicit_span (q_ne π) (q_inj D.hp) _ (D.ramified_siegel_polynomial n)

def explicitBasis (n : ℕ) : Basis (Idx n) ParamRing (D.seriesModule n) :=
  (Basis.span (b_independent _ _ _)).map (LinearEquiv.ofEq _ _ (D.basis_span n))

theorem explicitBasis_apply (n : ℕ) (i : Idx n) :
    (D.explicitBasis n i : Bivar) = b (q π) (D.ω (-1)) n i := by
  rw [explicitBasis,Basis.map_apply,Basis.span_apply]
  rfl

end RamifiedSiegelSeries.Local.SiegelModule.Datum
