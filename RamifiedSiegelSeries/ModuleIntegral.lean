module

public import RamifiedSiegelSeries.ModuleGeneration
public import RamifiedSiegelSeries.ModulePadic

/-!
# The same span defined by the absolutely convergent integrals

The polynomial tuples can be specified entirely on a right half-plane.
This also makes the statement applicable to the odd-prime model with
the character normalized by the Hilbert symbol.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Polynomial Matrix MeasureTheory Finset SiegelModule
open scoped Classical
namespace SiegelModule.Datum

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] [IsDomain O]
  [IsDiscreteValuationRing O] [IsFractionRing O F] {π : O} [Finite (Level π 1)]
  [MeasurableSpace F] [MeasurableAdd₂ F] (D : Datum π F)

omit [MeasurableAdd₂ F] [Finite (Level π 1)] in
theorem character_sq (x : F) (hx : x ≠ 0) : D.ω x ^ 2 = 1 := by
  have aux (a : O) (ha : algebraMap O F a ≠ 0) :
      D.ω (algebraMap O F a) ^ 2 = 1 := by
    have ha' : a ≠ 0 := fun h => ha (by rw [h,map_zero])
    obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha' D.hp
    have he := congrArg (fun b : O => (D.ω (algebraMap O F b))^2) hu
    simp only [map_mul,D.hω.1,mul_pow,D.hω.2.2.1 _ u.isUnit,mul_one,map_pow,D.hω.map_pow] at he
    rw [he,← pow_mul,Nat.mul_comm,pow_mul,D.hπ,one_pow]
  rcases integral_or_inv_integral O x with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [← ha]
    exact aux a (ha.trans_ne hx)
  · have he := aux a (ha.trans_ne (inv_ne_zero hx))
    rwa [ha,D.hω.map_inv hx,inv_pow,inv_eq_one] at he

private theorem ext_on_right (hp : Irreducible π) (c : ℝ) {P Q : ℂ[X]}
    (h : ∀ σ : ℂ, c < σ.re → P.eval (q π ^ (-σ)) = Q.eval (q π ^ (-σ))) : P = Q := by
  obtain ⟨k,hk⟩ := exists_nat_gt c
  apply eq_of_infinite_eval_eq
  have hi : Function.Injective (fun j : ℕ => (q π ^ (k+j))⁻¹) := by
    intro i j hij
    exact Nat.add_left_cancel (q_inj hp (inv_injective hij))
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨i,rfl⟩
  have hh : c < ((↑(k+i) : ℂ)).re := by
    rw [Complex.natCast_re]
    exact hk.trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _))
  simpa only [Set.mem_ofPred_eq,Complex.cpow_neg,Complex.cpow_natCast] using h _ hh

/-- Definition by integration alone, without mentioning a continuation. -/
def integralForms (n : ℕ) : Set (Fin (n+1) → ℂ[X]) :=
  {u | ∃ B : Matrix (Fin n) (Fin n) O, B.IsSymm ∧ B.det ≠ 0 ∧
    ∀ σ : ℂ, (n : ℝ)*(n+1)/2 < σ.re → ∀ t : Fin (n+1),
      Integrable (siegelIntegrand D.ψ B
        (fun X => sectionAt π D.ω (center n σ) t (bigCell X))) (D.μ n) ∧
      (u t).eval (q π ^ (-σ)) =
        ramifiedSeries (D.μ n) D.ψ B (sectionAt π D.ω (center n σ) t)}

variable [MeasurableMul₂ F]

theorem integralForms_eq (n : ℕ) : D.integralForms n = D.forms n := by
  have hi (B : Matrix (Fin n) (Fin n) O) (σ : ℂ) (hr : (n : ℝ)*(n+1)/2 < σ.re)
      (t : Fin (n+1)) :=
    siegelSeries_integral (D.hl n) (D.hv n) D.hp D.hψ D.hω D.character_sq
      (s := center n σ) (by simpa [center,Complex.div_ofNat_re] using hr) B t
  ext u
  constructor
  · rintro ⟨B,hs,hd,he⟩
    obtain ⟨v,hv,_⟩ := D.existsUnique_form B hs hd
    have huv : u = v := by
      funext t
      apply ext_on_right D.hp ((n : ℝ)*(n+1)/2)
      intro σ hr
      rw [(he σ hr t).2,hv σ t,uncenteredSeries,(hi B σ hr t).2]
    exact ⟨B,hs,hd,huv.symm ▸ hv⟩
  · rintro ⟨B,hs,hd,he⟩
    exact ⟨B,hs,hd,fun σ hr t => ⟨(hi B σ hr t).1,(he σ t).trans (hi B σ hr t).2⟩⟩

/-- Membership for the polynomial tuples specified by the convergent integrals. -/
theorem ramified_siegel_integral (n : ℕ) (u : Fin (n+1) → ℂ[X]) :
    u ∈ Submodule.span ℂ[X] (D.integralForms n) ↔
    Criterion (q π) (D.ω (-1)) n (∑ t : Fin (n+1), C (u t) * X^(n-t.val)) := by
  rw [D.integralForms_eq,D.ramified_siegel_module]

end SiegelModule.Datum

namespace PadicModel
variable (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2)

/-- On the punctured field the chosen character is the conic sign (p,x). -/
theorem moduleDatum_hilbert (x : ℚ_[p]) (hx : x ≠ 0) :
    (moduleDatum p h2).ω x = Hasse.conicSign (p : ℚ_[p]) x := by
  let D := moduleDatum p h2
  have aux (a : ℤ_[p]) (ha : (a : ℚ_[p]) ≠ 0) :
      D.ω a = Hasse.conicSign (p : ℚ_[p]) a := by
    have ha' : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha' D.hp
    have he : a = (p : ℤ_[p])^k * (↑u⁻¹ : ℤ_[p]) := by rw [← hu, mul_assoc]; simp
    rw [he, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
    have hc := Hasse.hilbert_conic h2 (isUnit_one (M := ℤ_[p])) (u⁻¹).isUnit D.hω 1 k
    have huπ : D.ω (p : ℚ_[p]) = D.ω (-1) := moduleDatum_uniformizer p h2
    have hn : D.ω (-1) ^ 2 = 1 := D.character_sq _ (by simp)
    rw [D.hω.1,D.hω.map_pow,huπ,Hasse.pow_mod hn]
    simpa [Hasse.hilbert,D.hω.one] using hc.symm
  rcases integral_or_inv_integral ℤ_[p] x with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [← ha]
    exact aux a (ha.trans_ne hx)
  · have hi := aux a (ha.trans_ne (inv_ne_zero hx))
    change (a : ℚ_[p]) = x⁻¹ at ha
    have hc : Hasse.Soluble (p : ℚ_[p]) x ↔ Hasse.Soluble (p : ℚ_[p]) x⁻¹ := by
      have hh := Hasse.soluble_square hx x⁻¹ (p : ℚ_[p])
      rw [sq, mul_assoc, mul_inv_cancel₀ hx, mul_one] at hh
      exact (Hasse.soluble_comm _ _).trans (hh.trans (Hasse.soluble_comm _ _))
    have hs : (D.ω x)⁻¹ = D.ω x :=
      (inv_eq_of_mul_eq_one_left (by rw [← sq,D.character_sq x hx]))
    rw [ha,D.hω.map_inv hx,hs,Hasse.conicSign,← hc] at hi
    exact hi

/-- Concrete specialization with normalized Haar measure on Q_p and ε = (−1/p). -/
theorem ramified_siegel_module (n : ℕ) (u : Fin (n+1) → ℂ[X]) :
    u ∈ Submodule.span ℂ[X] ((moduleDatum p h2).integralForms n) ↔
    Criterion (p : ℂ) (Hasse.legendre (-1 : ℤ_[p])) n
      (∑ t : Fin (n+1), C (u t) * X^(n-t.val)) := by
  rw [(moduleDatum p h2).ramified_siegel_integral,moduleDatum_q,
    Hasse.legendre_eq (moduleDatum p h2).hω isUnit_one.neg]
  simp

end PadicModel
end RamifiedSiegelSeries.Local
