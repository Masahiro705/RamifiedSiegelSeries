module

public import RamifiedSiegelSeries.TrivialAdvance

/-! # Changing the distinguished exponent at a tie -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local.Trivial
open Matrix Finset Insertion
open scoped Classical

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    {π : O} {ψ : AddChar F ℂ} {ω : F → ℂ} [∀ i, Fintype (Level π i)]
    {m e : ℕ} {A : Fin m → ℕ} {α : Fin m → O} {a b : O} {z : ℂ}

def Regular (p : Params) (n : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ 2*n+2 → 1-p.q^i*p.T^2 ≠ 0

theorem Regular.lower {p : Params} (h : Regular p (m+1)) : Regular p m :=
  fun _ hi => h _ (by omega)

theorem Regular.raise {p : Params} (h : Regular p (m+1)) : Regular (raiseParam p) m := by
  intro i hi
  change 1-p.q^i*(p.q*p.T)^2 ≠ 0
  rw [mul_pow,← mul_assoc,← pow_add]
  exact h _ (by omega)

private theorem descent_sub (p : Params) (hq : p.q ≠ 0) (m : ℕ) (Y k a b : ℂ)
    (f g h : ℂ → ℂ) (he : ∀ y, k * (g y - f y) = (a-b)*y*h y) :
    k * (descent p (m+1) g Y - descent p (m+1) f Y) =
      (a-b)*Y*descent p m h Y := by
  rw [descent,descent,descent,scale_succ]
  linear_combination (norm := (field_simp; ring)) (1-p.T*Y)*(1+p.q*p.T*Y)*(he Y) +
    p.q*scale p m*(Y-1)*(Y+p.q)*(he (Y/p.q))

private theorem combine (x y a b c d e f Y U V T S R W : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : x*U+a*Y*T = S) (hv : x*V+b*Y*T = S)
    (hd : y*(R-W) = (e-f)*Y*S) (hp : c*b=d*a) (hq : (e-f)*x=(c-d)*y) :
    c*Y*V - d*Y*U = R-W := by
  apply mul_left_cancel₀ (mul_ne_zero hx hy)
  linear_combination c*Y*y*hv - d*Y*y*hu - x*hd - Y^2*y*T*hp - Y*S*hq

variable (H : Aux π ω z) (hψ : ConductorZero π ψ)
include H

set_option maxHeartbeats 600000 in
theorem rec_swap (hα : ∀ i, IsUnit (α i)) (ha : IsUnit a) (hb : IsUnit b)
    (hA : ∀ i, A i ≤ e+1) (σ Y : ℂ) (hr : Regular (seriesParams hψ ω z σ) (m+2))
    (ha₁ : Rec hψ ω z A α a e σ Y)
    (hb₁ : Rec hψ ω z A α b (e+1) σ Y)
    (ha₂ : ∀ y, Rec hψ ω z A α a e (σ-1) y)
    (hb₂ : ∀ y, Rec hψ ω z A α b (e+1) (σ-1) y)
    (h : Rec hψ ω z (Fin.cons e A) (Fin.cons a α) b (e+1) σ Y) :
    Rec hψ ω z (Fin.cons (e+1) A) (Fin.cons b α) a e σ Y := by
  let p := seriesParams hψ ω z σ
  let k := 1-scale (raiseParam p) (m+1)
  let u := signs ω α
  let v := ω (algebraMap O F (-a))
  let w := ω (algebraMap O F (-b))
  have hz : p.z ≠ 0 := H.ne
  have hπ : p.pi = 1 := by simp [p,seriesParams,H.hπ]
  have hv : v^2 = 1 := H.hω.2.2.1 _ ha.neg
  have hw : w^2 = 1 := H.hω.2.2.1 _ hb.neg
  have hu (i : Fin m) : u i^2 = 1 := H.hω.2.2.1 _ (hα i).neg
  obtain ⟨hp,hq⟩ := step_cross hz hπ (H.g4 hψ σ) hu hv hw hA
  let f := series hψ (Fin.cons e A) (Fin.cons a α) (σ-1)
  let g := series hψ (Fin.cons (e+1) A) (Fin.cons b α) (σ-1)
  have hd := descent_sub p (pow_ne_zero 2 hz) m Y k (stepCoefficient (raiseParam p) u v A e)
    (stepCoefficient (raiseParam p) u w A (e+1)) f g (series hψ A α (σ-1)) (by
      intro y
      have h₁ := ha₂ y
      have h₂ := hb₂ y
      simp only [Rec,gunjiStep,H.shift hψ] at h₁ h₂
      unfold k f g p u v w
      linear_combination h₂ - h₁)
  have hx : 1-scale p (m+1) ≠ 0 := hr _ (by omega)
  have hy : k ≠ 0 := hr.raise _ (by omega)
  simp only [Rec,gunjiStep,signs_cons] at ha₁ hb₁ h ⊢
  have hc := combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy ha₁ hb₁ hd hp hq
  rw [series_swap H.hp H.ht hψ H.hω H.hsq]
  unfold p u v w f g at hc
  linear_combination h + hc

end RamifiedSiegelSeries.Local.Trivial
