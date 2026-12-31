module

public import RamifiedSiegelSeries.GlobalSiegelTwo
public import RamifiedSiegelSeries.GlobalCompareTwo

/-!
# Prime-level plane weights in the degree-two flag series

For the trivial and tame quadratic characters the arithmetic coefficient
on the integral Plücker image is independent of both complex exponents.
The Levi residues recover the actual prime-level Siegel series. All
orientations are retained, so the residues vanish for odd characters
when the archimedean weight is zero.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Local Local.PadicModel Complex Filter Topology

variable {p : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

/-- The two types of character used in the prime-level Hecke matrices. -/
def PrimeCharacter (p : ℕ) [Fact p.Prime] (ω : ℚ_[p] → ℂ) : Prop :=
  TameQuadratic (p:ℤ_[p]) ω ∨ ω = 1

theorem PrimeCharacter.trivial (p : ℕ) [Fact p.Prime] : PrimeCharacter p 1 := Or.inr rfl

theorem PrimeCharacter.unitParameter (h : PrimeCharacter p ω) : UnitParameter ℤ_[p] ω := by
  rcases h with h|rfl
  · exact h.unitParameter
  · constructor <;> intros <;> simp

theorem PrimeCharacter.tame (h : PrimeCharacter p ω) (t : ℤ_[p]) (ht : (p:ℤ_[p]) ∣ t-1) :
    ω (algebraMap ℤ_[p] ℚ_[p] t) = 1 := by
  rcases h with h|rfl
  · exact h.2.1 t ht
  · rfl

theorem PrimeCharacter.square (h : PrimeCharacter p ω) (t : ℤ_[p]) (ht : IsUnit t) :
    ω (algebraMap ℤ_[p] ℚ_[p] t)^2 = 1 := by
  rcases h with h|rfl
  · exact h.2.2.1 t ht
  · simp

variable {n : ℕ} (hω : PrimeCharacter p ω)

include hω in
theorem levelSeries_cusp (i : Fin (n+1)) (g : Sp n ℝ) (s : ℂ) :
    levelSeries p ω i g s = cusp (p:ℤ_[p]) ω i g s := by
  have hm := hω.unitParameter
  have hn := hω.tame
  have hq := hω.square
  rcases hω with ht|rfl
  · exact levelSeries_eq p i g s ht
  · have hp := PadicInt.irreducible_p (p := p)
    rw [trivialSeries_eq,cusp_parameter hp (Trivial.unitParameter ℚ_[p] hp n 0)
      (Trivial.tame ℚ_[p] hp n 0) (fun t ht => by rw [Trivial.unit hp _ _ ht,one_pow])
      i hm hn hq (fun _ ht => Trivial.unit hp n 0 ht)]

def oppositeEquiv (hn : 0 < n) : Equiv.Perm (oriented n) where
  toFun v := ⟨-v.val,oriented_neg hn v.property⟩
  invFun v := ⟨-v.val,oriented_neg hn v.property⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)

theorem summand_opposite (g : Sp n ℝ) (s : ℂ) (v : Vec n) :
    summand (metric g) s (-v) = summand (metric g) s v := by
  have he : (fun j => ((-v) j : ℝ)) = -(fun j => (v j : ℝ)) := by ext; simp
  simp only [summand,height,he,Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]

/-- In weight zero at infinity, odd parity kills the actual prime-level sum
by pairing the two orientations. This argument also holds for totalized sums. -/
theorem levelSeries_odd (hω : TameQuadratic (p:ℤ_[p]) ω) (hodd : ω (-1) = -1)
    (hn : 0 < n) (i : Fin (n+1)) (g : Sp n ℝ) (s : ℂ) :
    levelSeries p ω i g s = 0 := by
  let f := fun v : oriented n =>
    finitePart (standardSection (p:ℤ_[p]) ω i) v * summand (metric g) s v.val
  have h (v : oriented n) : f (oppositeEquiv hn v) = - f v := by
    have he : plucker (liftFrame (oppositeEquiv hn v)) = -plucker (liftFrame v) :=
      (liftFrame_spec _).trans (congrArg Neg.neg (liftFrame_spec v).symm)
    have hw := weight_neg PadicInt.irreducible_p hω.unitParameter hω.2.1 hω.2.2.1 i he
    change weight _ _ _ _ * summand _ _ (-v.val) = -(weight _ _ _ _ * _)
    rw [hw,hodd,neg_one_mul,neg_mul,summand_opposite]
  have he := (oppositeEquiv hn).tsum_eq f
  simp_rw [h,tsum_neg] at he
  have hz : ∑' v, f v = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    rw [two_mul,mul_zero,← neg_eq_iff_add_eq_zero]
    exact he
  rw [levelSeries_eq p i g s hω]
  change _ * (∑' v, f v) = _
  rw [hz,mul_zero]

variable (i : Fin (2+1)) (g : Sp 2 ℝ) {s : ℂ}

include hω in
theorem levelSeries_cosets_two (hs : s ∈ domain₂) :
    levelSeries p ω i g s = (1 + ω (-1))/2 *
      ∑' c : Coset 2, weight (p:ℤ_[p]) ω i c.out * (volSq c.out g : ℂ)^(-s) := by
  have hp := PadicInt.irreducible_p (p := p)
  let f := fun v : oriented 2 =>
    finitePart (standardSection (p:ℤ_[p]) ω i) v * summand (metric g) s v.val
  let e := signedCosetEquiv (by decide : 0 < 2)
  have hh : Summable (fun x => f (e x)) :=
    (cusp_summable_two hp hω.unitParameter hω.tame hω.square i g hs).comp_injective e.injective
  rw [levelSeries_cusp hω]
  change _ * (∑' v, f v) = _
  rw [← e.tsum_eq f,hh.tsum_prod,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [tsum_fintype,Fintype.sum_bool]
  have en : (e (c,true)).val = -plucker c.out := rfl
  have ep : (e (c,false)).val = plucker c.out := rfl
  have hw : finitePart (standardSection (p:ℤ_[p]) ω i) (e (c,true)) =
      ω (-1) * weight (p:ℤ_[p]) ω i c.out :=
    weight_neg hp hω.unitParameter hω.tame hω.square i ((liftFrame_spec _).trans en)
  have hw' : finitePart (standardSection (p:ℤ_[p]) ω i) (e (c,false)) =
      weight (p:ℤ_[p]) ω i c.out :=
    weight_eq hp hω.unitParameter hω.tame hω.square i ((liftFrame_spec _).trans ep)
  unfold f
  rw [hw,hw',en,ep,summand_opposite,← metric_term g c.out]
  ring

include hω in
theorem levelSeries_even_two (heven : ω (-1) = 1) (hs : s ∈ domain₂) :
    levelSeries p ω i g s =
      ∑' c : Coset 2, weight (p:ℤ_[p]) ω i c.out * (volSq c.out g : ℂ)^(-s) := by
  rw [levelSeries_cosets_two hω i g hs,heven,one_add_one_eq_two,div_self (by norm_num),one_mul]

theorem quadratic_cosets_two (h : TameQuadratic (p:ℤ_[p]) ω)
    (heven : ω (-1) = 1) (hs : s ∈ domain₂) :
    levelSeries p ω i g s =
      ∑' c : Coset 2, weight (p:ℤ_[p]) ω i c.out * (volSq c.out g : ℂ)^(-s) :=
  levelSeries_even_two (Or.inl h) i g heven hs

theorem trivial_cosets_two (p : ℕ) [Fact p.Prime] (hs : s ∈ domain₂) :
    levelSeries p 1 i g s =
      ∑' c : Coset 2, weight (p:ℤ_[p]) (1:ℚ_[p] → ℂ) i c.out * (volSq c.out g : ℂ)^(-s) :=
  levelSeries_even_two (PrimeCharacter.trivial p) i g rfl hs

namespace Flag

def planeWeight (p : ℕ) [Fact p.Prime] (ω : ℚ_[p] → ℂ) (i : Fin (2+1)) : Plane → ℂ :=
  finitePart (standardSection (p:ℤ_[p]) ω i)

/-- The signed plane factor is the value of the finite standard section
at the chosen integral representative. -/
theorem planeWeight_eq (v : Plane) :
    planeWeight p ω i v = weight (p:ℤ_[p]) ω i (liftFrame v) := rfl

include hω in
theorem planeWeight_bound (v : Plane) : ‖planeWeight p ω i v‖ ≤ 1 :=
  finitePart_bound PadicInt.irreducible_p hω.unitParameter hω.tame hω.square i v

include hω in
theorem prime_base (s : ℂ) : base g (planeWeight p ω i) s = levelSeries p ω i g s := by
  rw [base_eq,levelSeries_cusp hω]
  rfl

def primeCompleted (p : ℕ) [Fact p.Prime] (ω : ℚ_[p] → ℂ) (i : Fin (2+1)) (g : Sp 2 ℝ) :=
  completed g (planeWeight p ω i)

include hω in
theorem prime_meromorphic {σ α : ℂ → ℂ} (dσ : Differentiable ℂ σ) (dα : Differentiable ℂ α) :
    MeromorphicOn (fun z => primeCompleted p ω i g (σ z) (α z))
      {z | tube (σ z) (α z)} :=
  completed_meromorphic g _ (planeWeight_bound hω i) dσ dα

include hω in
theorem prime_primitive_sum {a b : ℂ} (ha : 2 < a.re) (hb : 3/2 < b.re) :
    HasSum (fun x : Plane × Primitive =>
      riemannZeta (2*a) * (arch a * (weight (p:ℤ_[p]) ω i (liftFrame x.1) *
        (vol g x.1:ℂ)^(-b) * (lengthSq g (embed (liftFrame x.1) x.2.val):ℂ)^(-a))))
        (2 * primeCompleted p ω i g (b+a/2) a) :=
  primitive_sum g _ (planeWeight_bound hω i) ha hb

theorem prime_reflection (s a : ℂ) :
    primeCompleted p ω i g s (1-a) = primeCompleted p ω i g s a :=
  completed_reflection _ _ _ _

include hω in
theorem prime_residue_one (hs : 5/2 < s.re) :
    Tendsto (fun a => (a-1) * primeCompleted p ω i g s a)
      (𝓝[≠] 1) (𝓝 (levelSeries p ω i g s)) := by
  rw [← prime_base hω]
  exact residue_one g _ (planeWeight_bound hω i) hs

include hω in
theorem prime_residue_zero (hs : 5/2 < s.re) :
    Tendsto (fun a => a * primeCompleted p ω i g s a)
      (𝓝[≠] 0) (𝓝 (-levelSeries p ω i g s)) := by
  rw [← prime_base hω]
  exact residue_zero g _ (planeWeight_bound hω i) hs

theorem quadratic_residues (h : TameQuadratic (p:ℤ_[p]) ω) (hs : 5/2 < s.re) :
    Tendsto (fun a => (a-1) * primeCompleted p ω i g s a)
      (𝓝[≠] 1) (𝓝 (levelSeries p ω i g s)) ∧
    Tendsto (fun a => a * primeCompleted p ω i g s a)
      (𝓝[≠] 0) (𝓝 (-levelSeries p ω i g s)) :=
  ⟨prime_residue_one (Or.inl h) i g hs,prime_residue_zero (Or.inl h) i g hs⟩

theorem trivial_residues (p : ℕ) [Fact p.Prime] (hs : 5/2 < s.re) :
    Tendsto (fun a => (a-1) * primeCompleted p 1 i g s a)
      (𝓝[≠] 1) (𝓝 (levelSeries p 1 i g s)) ∧
    Tendsto (fun a => a * primeCompleted p 1 i g s a)
      (𝓝[≠] 0) (𝓝 (-levelSeries p 1 i g s)) :=
  ⟨prime_residue_one (PrimeCharacter.trivial p) i g hs,
    prime_residue_zero (PrimeCharacter.trivial p) i g hs⟩

theorem odd_residues (h : TameQuadratic (p:ℤ_[p]) ω) (hodd : ω (-1) = -1)
    (hs : 5/2 < s.re) :
    Tendsto (fun a => (a-1) * primeCompleted p ω i g s a) (𝓝[≠] 1) (𝓝 0) ∧
    Tendsto (fun a => a * primeCompleted p ω i g s a) (𝓝[≠] 0) (𝓝 0) := by
  simpa only [levelSeries_odd h hodd (by decide : 0 < 2) i g s,neg_zero] using
    quadratic_residues i g h hs

end Flag

end RamifiedSiegelSeries.Spherical
