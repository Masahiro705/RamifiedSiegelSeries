module

public import RamifiedSiegelSeries.ModuleSteps
public import RamifiedSiegelSeries.ModuleForms
public import RamifiedSiegelSeries.ModuleVanish
public import RamifiedSiegelSeries.ModuleLaurent

/-!
# The polynomial module of ramified Siegel series

In standard-section order, the tuple indexed by B has component t equal
to the coefficient of Y^(n-t). The characterization uses the actual
Jacquet polynomials of all nonsingular integral symmetric forms.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.SiegelModule.Datum
open Polynomial Matrix MeasureTheory Finset
open scoped Classical
variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsDomain O]
  [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} [Finite (Level π 1)]
  [MeasurableSpace F] [MeasurableAdd₂ F] (D : Datum π F)

omit [IsDomain O] [IsDiscreteValuationRing O] in
private theorem has_root (π : O) [Finite (Level π 1)] : ∃ z : ℂ, z^2 = q π := by
  refine ⟨(Real.sqrt (Nat.card (Level π 1) : ℝ) : ℂ),?_⟩
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rfl

theorem row_vanish {n : ℕ} (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ i, IsUnit (α i)) :
    Vanish (q π) D.G n (D.row A α hα) := by
  intro r a hr hn ha x y hx hy
  simp only [D.row_fin]
  apply jacquetPolynomial_vanish (D.hl n) (D.hv n) D.hp D.ht D.hψ D.hω A α hα D.hπ
    hr hn ha x y hx
  change y^2 = D.ω (-1) * q π ^ (2*a+1)
  rw [hy,D.G_sq,pow_succ]
  ring

theorem upper (n : ℕ) (v : Row) (hv : v ∈ D.span n) :
    Supported n v ∧ Vanish (q π) D.G n v := by
  constructor
  · refine support_span ?_ hv
    rintro _ ⟨A,α,hα,_,rfl⟩
    exact D.row_supported A α hα
  · refine vanish_span ?_ hv
    rintro _ ⟨A,α,hα,_,rfl⟩
    exact D.row_vanish A α hα

theorem generate_away (n : ℕ) (v : Row) (hs : Supported n v) (hv : Vanish (q π) D.G n v) :
    Sat (D.span n) v := by
  obtain ⟨z,hz⟩ := has_root π
  refine descent (q π) D.G (q_inj D.hp) (q_ne π) D.G_ne D.span D.upper ?_ ?_ ?_ ?_ n v hs hv
  · intro m
    exact ⟨_,D.row_mem (n := m) (fun _ => 0) (fun _ => 1) (fun _ => isUnit_one),
      D.row_last _ _ _⟩
  · intro m hm u hu
    rw [← one_smul ℂ[X] u]
    refine sat_span 1 ?_ hu
    rintro _ ⟨A,α,hα,_,rfl⟩
    rw [one_smul]
    exact D.sign_sat hz hα (.inl hm)
  · intro m hm u hu
    refine sat_span _ ?_ hu
    rintro _ ⟨A,α,hα,_,rfl⟩
    exact D.wall_sat hz hα hm
  · intro m _
    exact ⟨_,D.row_mem (n := m) (fun _ => 0) (fun _ => 1) (fun _ => isUnit_one),
      D.row_last _ _ _,D.sign_sat hz _ (.inr (by simp))⟩

/-- Exponents in {0,1} already suffice after localization at X = 0. -/
theorem generate_origin (n : ℕ) (v : Row) (hs : Supported n v) (hl : Low n v) :
    AtZero (D.small n) v := by
  obtain ⟨z,hz⟩ := has_root π
  refine atZero_of_steps D.small ?_ ?_ n v hs hl
  · intro m
    exact ⟨_,D.small_mem (n := m) (fun _ => 0) (fun _ => 1) (fun _ => isUnit_one)
      (fun _ => Nat.zero_le _), D.row_supported _ _ _,D.row_low _ _ _ hz,D.row_last _ _ _⟩
  · intro m u hu
    refine atZero_span ?_ hu
    rintro _ ⟨A,α,hα,hA,rfl⟩
    exact D.small_atZero hz hα hA

theorem mem_span_iff (n : ℕ) (v : Row) :
    v ∈ D.span n ↔ Supported n v ∧ Low n v ∧ Vanish (q π) D.G n v := by
  constructor
  · intro h
    obtain ⟨hs,hv⟩ := D.upper n v h
    refine ⟨hs,low_span ?_ h,hv⟩
    rintro _ ⟨A,α,hα,_,rfl⟩
    obtain ⟨z,hz⟩ := has_root π
    exact D.row_low A α hα hz
  · rintro ⟨hs,hl,hv⟩
    obtain ⟨P,hP,h⟩ := D.generate_origin n v hs hl
    exact mem_of_both (D.generate_away n v hs hv) ⟨P,hP,D.small_le n h⟩

/-- Theorem 1 in standard-section coordinates, for all integral nonsingular indices.
One polynomial scalar acts simultaneously on all n+1 components. -/
theorem ramified_siegel_module (n : ℕ) (u : Fin (n+1) → ℂ[X]) :
    u ∈ Submodule.span ℂ[X] (D.forms n) ↔
    Criterion (q π) (D.ω (-1)) n (∑ t : Fin (n+1), C (u t) * X^(n-t.val)) := by
  rw [D.forms_eq]
  exact tuple_span_iff (q π) D.G (D.ω (-1)) (q_inj D.hp) (q_ne π) D.G_ne D.G_sq
    n _ (D.mem_span_iff n) u

/-- The generating polynomials P_B(T,Y) of all integral nonsingular indices. -/
def generators (n : ℕ) : Set (Polynomial ℂ[X]) :=
  (fun u : Fin (n+1) → ℂ[X] => ∑ t : Fin (n+1), C (u t) * X^(n-t.val)) '' D.forms n

/-- Theorem 1 as a submodule of the polynomial ring in the rank variable Y. -/
theorem ramified_siegel_polynomial (n : ℕ) (P : Polynomial ℂ[X]) :
    P ∈ Submodule.span ℂ[X] (D.generators n) ↔ Criterion (q π) (D.ω (-1)) n P := by
  rw [generators,D.forms_eq,Set.image_image]
  exact polynomial_span_iff (q π) D.G (D.ω (-1)) (q_inj D.hp) (q_ne π) D.G_ne D.G_sq
    n _ (D.mem_span_iff n) P

/-- After inverting the series parameter only the signed specializations remain. -/
theorem ramified_siegel_laurent (n : ℕ) (u : Fin (n+1) → LaurentPolynomial ℂ) :
    u ∈ Submodule.span (LaurentPolynomial ℂ)
      ((fun v : Fin (n+1) → ℂ[X] => fun i => toLaurent (v i)) '' D.forms n) ↔
    LaurentCriterion (q π) (D.ω (-1)) n u := by
  rw [D.forms_eq,Set.image_image]
  exact laurent_span_iff (q π) D.G (D.ω (-1)) (q_inj D.hp) (q_ne π)
    D.G_ne D.G_sq n _ (D.mem_span_iff n) u

/-- A single finite list of diagonal indices and a single coefficient list
realize every component, including the two extreme sections. -/
theorem finite_diagonal_expansion (n : ℕ) (u : Fin (n+1) → ℂ[X]) :
    Criterion (q π) (D.ω (-1)) n (∑ t : Fin (n+1), C (u t) * X^(n-t.val)) ↔
    ∃ (N : ℕ) (a : Fin N → ℂ[X]) (A : Fin N → Fin n → ℕ) (α : Fin N → Fin n → O)
      (hα : ∀ i j, IsUnit (α i j)), ∀ t : Fin (n+1),
      u t = ∑ i, a i * jacquetPolynomial (D.hl n) (D.hv n) D.hp D.ht D.hψ D.hω
        (A i) (α i) (hα i) t := by
  rw [← D.ramified_siegel_module,D.forms_eq]
  let S := coordinates n '' D.rows n (fun _ => True)
  constructor
  · intro h
    obtain ⟨l,hl⟩ := (Finsupp.mem_span_iff_linearCombination ℂ[X] S u).mp h
    have hh (s : S) : ∃ (A : Fin n → ℕ) (α : Fin n → O) (hα : ∀ j, IsUnit (α j)),
        s.val = coordinates n (D.row A α hα) := by
      obtain ⟨v,⟨A,α,hα,_,rfl⟩,he⟩ := s.property
      exact ⟨A,α,hα,he.symm⟩
    choose A α hα he using hh
    let e := (Fintype.equivFin (↥l.support)).symm
    refine ⟨_,fun i => l (e i), fun i => A (e i), fun i => α (e i),fun i => hα (e i),?_⟩
    intro t
    rw [← hl,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,← Finset.sum_attach]
    symm
    apply Fintype.sum_equiv e
    intro i
    rw [Pi.smul_apply,he,smul_eq_mul,← D.row_fin]
    rfl
  · rintro ⟨N,a,A,α,hα,he⟩
    have hh : u = ∑ i, a i • coordinates n (D.row (A i) (α i) (hα i)) := by
      funext t
      rw [he,Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [← D.row_fin]; rfl
    rw [hh]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨_,⟨A i,α i,hα i,trivial,rfl⟩,rfl⟩

end RamifiedSiegelSeries.Local.SiegelModule.Datum
