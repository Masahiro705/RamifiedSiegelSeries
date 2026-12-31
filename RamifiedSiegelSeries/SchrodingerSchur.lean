module

public import RamifiedSiegelSeries.StoneVonNeumann

/-!
# Uniqueness up to scalar and compatibility with reflection

The commutant is computed on point projections. An intertwiner implementing
a linear symplectic action commutes with reflection, because the latter has
trace one and conjugation preserves the trace.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n : ℕ}

local notation "W" => (Fin n → V)
local notation "L" => (W → ℂ)
local notation "G" => (L ≃ₗ[ℂ] L)

/-- Schur's lemma by point projections and translations. -/
theorem schrodinger_commutant (hp : Function.Surjective B.flip) (hψ : ψ ≠ 0)
    (T : Module.End ℂ L)
    (ht : ∀ (a : Heis B n) f, T (schrodinger ψ a f) = schrodinger ψ a (T f)) :
    ∃ c : ℂ, ∀ f, T f = c • f := by
  refine ⟨T (point 0) 0, fun f => ?_⟩
  funext y
  have h := congrArg T (modulation_select hp hψ f y)
  rw [map_sum] at h
  simp only [map_smul, ht, modulation_select hp hψ] at h
  have he : schrodinger ψ (⟨-y,0,0⟩ : Heis B n) (point 0) = point y := by
    funext x
    simp [schrodinger_apply, AddChar.map_zero_eq_one, point, ← sub_eq_add_neg, sub_eq_zero]
  have hpt : T (point y) y = T (point 0) 0 := by
    rw [← he, ht]
    simp [schrodinger_apply, AddChar.map_zero_eq_one]
  have hn : (Fintype.card W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  simpa only [Pi.smul_apply, smul_eq_mul, hpt, show point y y = 1 by simp [point],
    mul_one, mul_assoc, mul_comm (f y)] using congrFun h y

/-- Covariance relative to an automorphism of the Heisenberg group. -/
def Implements (ψ : AddChar K ℂ) (g : MulAut (Heis B n)) (T : G) : Prop :=
  ∀ a f, T (schrodinger ψ a f) = schrodinger ψ (g a) (T f)

variable {g : MulAut (Heis B n)} {S T : ((Fin n → V) → ℂ) ≃ₗ[ℂ] ((Fin n → V) → ℂ)}

theorem Implements.scalar (hp : Function.Surjective B.flip) (hψ : ψ ≠ 0)
    (hs : Implements ψ g S) (ht : Implements ψ g T) :
    ∃ c : ℂ, ∀ f, S f = c • T f := by
  obtain ⟨c,hc⟩ := schrodinger_commutant hp hψ (T.symm.toLinearMap.comp S.toLinearMap) (by
    intro a f
    change T.symm (S (schrodinger ψ a f)) = schrodinger ψ a (T.symm (S f))
    apply T.injective
    rw [T.apply_symm_apply, hs, ht, T.apply_symm_apply])
  refine ⟨c, fun f => ?_⟩
  have h : T.symm (S f) = c • f := hc f
  rw [← T.apply_symm_apply (S f), h, map_smul]

omit [Fintype V] in
theorem Implements.mul {g' : MulAut (Heis B n)}
    (hs : Implements ψ g S) (ht : Implements ψ g' T) :
    Implements ψ (g * g') (S * T) := by
  intro a f
  rw [mul_apply_eq_comp, ht, hs]
  rfl

/-- Existence follows by twisting the Schrödinger representation. -/
theorem implements_exists (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) (hc : ∀ z : K, g ⟨0,0,z⟩ = ⟨0,0,z⟩) :
    ∃ T, Implements ψ g T := by
  apply stone_von_neumann hs hp h2 hψ ((rho h2 ψ).comp g.toMonoidHom)
  · intro z f
    change schrodinger ψ (g ⟨0,0,z⟩) f = _
    rw [hc]
    funext x
    simp [schrodinger_apply]
  · intro U hu
    apply schrodinger_irreducible hp hψ U
    intro a
    obtain ⟨b,rfl⟩ := g.surjective a
    exact hu b

omit [Fintype V] in
theorem tuple_neg_fixed (h2 : (2:K) ≠ 0) (x : W) (hx : -x = x) : x = 0 := by
  have he : (2:K) • x = 0 := by rw [two_smul]; simpa only [hx] using neg_add_cancel x
  exact (smul_eq_zero.mp he).resolve_left h2

omit [AddCommGroup V] in
private theorem point_expansion (T : G) (f : L) (x : W) :
    T f x = ∑ y, f y * T (point y) x := by
  have h : (∑ y, f y • point y) = f := by funext y; simp [point]
  conv => lhs; rw [← h, map_sum]
  simp [map_smul]

/-- Cyclicity of the trace, evaluated in the point basis. -/
private theorem reflection_trace (T : G) (h2 : (2:K) ≠ 0) :
    ∑ x : W, T (fun y => T.symm (point x) (-y)) x = 1 := by
  conv => lhs; arg 2; ext x; rw [point_expansion T]
  rw [sum_comm]
  have he (y : W) : (∑ x, T.symm (point x) (-y) * T (point y) x) = point y (-y) := by
    simp_rw [mul_comm (T.symm (point _) _)]
    rw [← point_expansion, T.symm_apply_apply]
  simp_rw [he]
  have h (y : W) : -y = y ↔ y = 0 := ⟨tuple_neg_fixed h2 y, by rintro rfl; simp⟩
  simp [point, h]

omit [Fintype V] in
def reflection : G where
  toFun f x := f (-x)
  invFun f x := f (-x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by simp
  right_inv _ := by simp

omit [Fintype V] in
theorem reflection_covariance (ψ : AddChar K ℂ) (a : Heis B n) (f : L) :
    reflection (schrodinger ψ a f) =
      schrodinger ψ (⟨-a.r,-a.s,a.z⟩ : Heis B n) (reflection f) := by
  funext x
  simp [reflection, schrodinger_apply, add_comm (-x)]

theorem Implements.reflection_commutes (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) (ht : Implements ψ g T)
    (hg : ∀ a, g ⟨-a.r,-a.s,a.z⟩ = ⟨-(g a).r,-(g a).s,(g a).z⟩) :
    ∀ (f : L) (x : W), T (fun y => f (-y)) x = T f (-x) := by
  let j : G := T * (reflection : G) * T.symm * (reflection : G)
  have hj (a : Heis B n) (f : L) : j (schrodinger ψ (g a) f) = schrodinger ψ (g a) (j f) := by
    have he (b : Heis B n) (u : L) :
        T.symm (schrodinger ψ (g b) u) = schrodinger ψ b (T.symm u) := by
      apply T.injective
      rw [T.apply_symm_apply, ht, T.apply_symm_apply]
    simp only [j, mul_apply_eq_comp, reflection_covariance, ← hg, he, neg_neg]
    exact ht a _
  obtain ⟨c,hc⟩ := schrodinger_commutant hp hψ j.toLinearMap (by
    intro a; obtain ⟨b,rfl⟩ := g.surjective a; exact hj b)
  have hconj (f : L) : T (reflection (T.symm f)) = c • reflection f := by
    have h := hc (reflection f)
    change T (reflection (T.symm (reflection (reflection f)))) = _ at h
    rwa [show reflection (reflection f) = f by funext x; simp [reflection]] at h
  have hneg (y : W) : -y = y ↔ y = 0 := ⟨tuple_neg_fixed h2 y, by rintro rfl; simp⟩
  have htrace := reflection_trace T h2
  change (∑ x : W, T (reflection (T.symm (point x))) x) = 1 at htrace
  simp only [hconj, Pi.smul_apply, smul_eq_mul, ← mul_sum] at htrace
  have hc1 : c = 1 := by simpa [reflection, point, hneg] using htrace
  intro f x
  have h := hconj (T f)
  rw [T.symm_apply_apply,hc1, one_smul] at h
  exact congrFun h x

end RamifiedSiegelSeries.FiniteFourier
