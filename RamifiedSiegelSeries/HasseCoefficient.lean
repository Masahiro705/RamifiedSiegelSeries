module

public import RamifiedSiegelSeries.HasseLayers

/-!
# Hasse expression for the three layers

Write W = z^n T in dimension n (here n=m+1), R = z W and z²=q.
In the notation of Gunji, Lemma 4.5, W=q^(n/2−σ), R=q^((n+1)/2−σ).
Keeping the numerator and denominator separate gives identities even
at zeros of the denominator. T and z are nonzero in the local application.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse
open Insertion

variable {m e : ℕ} {κ ε z W : ℂ}

def numerator (κ ε z W : ℂ) (A : Fin m → ℕ) (u : Fin m → ℂ) (e : ℕ) (v : ℂ) : ℂ :=
  let D := ∑ i, A i
  if m%2=1 then
    ε * eta κ A u * z^D * (z*W)^(e+1+(D+e)%2) *
      (1-W^2) * (1-starValue κ (extend A e) (extend u v)/(z*(z*W)))
  else
    -ε * eta κ (extend A e) (extend u v) * z^(D+e) * W^(e+1+D%2) *
      (1-(z*W)^2) * (1-starValue κ A u*z/W)

def denominator (κ z W : ℂ) (A : Fin m → ℕ) (u : Fin m → ℂ) (e : ℕ) (v : ℂ) : ℂ :=
  if m%2=1 then 1-starValue κ (extend A e) (extend u v)*W
  else 1-starValue κ A u*(z*W)

def formula (κ ε z W : ℂ) (A : Fin m → ℕ) (u : Fin m → ℂ) (e : ℕ) (v : ℂ) : ℂ :=
  numerator κ ε z W A u e v / denominator κ z W A u e v

private def layers (ε z W : ℂ) (A : Fin m → ℕ) (u : Fin m → ℂ) (e : ℕ) (v : ℂ) : ℂ :=
  z^(∑ i, A i) * (z*W)^(e+1) * (
    block ε A u e *
      (if count A e%2=1 then 1-W^2 else z⁻¹*(ε*v)*((z*W)^2-1)) +
    z*W * block ε A u (e+1) * (if count A (e+1)%2=1 then 1-(z^2)⁻¹ else 0))

theorem parity_count {A : Fin m → ℕ} (hA : ∀ i, A i ≤ e) :
    Insertion.r A (e+1) = count A e := by
  have h (i : Fin m) : (e+1-A i)%2=1 ↔ A i%2=e%2 := by have := hA i; omega
  simp only [Insertion.r,count,h]

private theorem factor_P (p : Params) (hπ : p.pi = 1) {A : Fin m → ℕ} (hA : ∀ i, A i ≤ e)
    {u b : Fin m → ℂ} (hu : ∀ i, p.g * b i = ε * u i) :
    Insertion.P p A b (e+1) =
    p.z^(∑ i, A i) * (p.z*(p.z^(m+1)*p.T))^(e+1) * block ε A u e := by
  have h (i : Fin m) : (e+1-A i)%2=1 ↔ A i%2=e%2 := by have := hA i; omega
  simp only [Insertion.P,block,hπ,one_mul,h,hu]
  rw [← mul_assoc p.z,← pow_succ',pow_add p.z (∑ i, A i),Nat.mul_comm (e+1),
    pow_mul,mul_pow (_ ^ _)]
  ring

private theorem three_layers (p : Params) (hπ : p.pi = 1) {A : Fin m → ℕ} (hA : ∀ i, A i ≤ e)
    {u b : Fin m → ℂ} {v c : ℂ} (hu : ∀ i, p.g * b i = ε * u i) (hv : p.g * c = ε*v) :
    Insertion.coefficient p b c A e = layers ε p.z (p.z^(m+1)*p.T) A u e v := by
  have hA' (i) : A i ≤ e+1 := (hA i).trans (Nat.le_succ _)
  have hW : p.q^(m+1)*p.T^2 = (p.z^(m+1)*p.T)^2 := by
    rw [Params.q,← pow_mul,Nat.mul_comm,pow_mul,mul_pow]
  have hR : p.q^(m+2)*p.T^2 = (p.z*(p.z^(m+1)*p.T))^2 := by
    rw [pow_succ',mul_assoc,hW,mul_pow p.z]; rfl
  rw [Insertion.coefficient,factor_P p hπ hA hu,factor_P p hπ hA' hu,
    parity_count hA,parity_count hA',layers,hW,hR,Insertion.L,mul_assoc _ p.g c,hv,
    Insertion.U,Params.q,pow_succ (p.z*(p.z^(m+1)*p.T)) (e+1)]
  ring

private theorem even_twist (hz : z ≠ 0) (hw : W ≠ 0) (B h x : ℂ) (hx : x^2=1) :
    B * (x*h*z⁻¹*((z*W)^2-1) + z*W*h*(1-(z^2)⁻¹)) * (1-x*W) =
      h*B*(z*W)*(1-W^2)*(1-x/(z*(z*W))) := by
  field_simp
  ring_nf
  simp only [hx]
  ring

private theorem odd_twist (hz : z ≠ 0) (hw : W ≠ 0) (B h x : ℂ) (hx : x^2=1) :
    B * (x*h*(1-W^2) + z*W*h*(1-(z^2)⁻¹)) * (1-x*(z*W)) =
      -h*B*W/z*(1-(z*W)^2)*(1-x*z/W) := by
  field_simp
  ring_nf
  simp only [hx]
  ring

private theorem layers_closed (hk : κ^2=1) (hε : ε^2=κ) (hz : z ≠ 0) (hw : W ≠ 0)
    (A : Fin m → ℕ) {u : Fin m → ℂ} {v : ℂ} (hu : ∀ i, u i^2=1) (hv : v^2=1) (e : ℕ) :
    layers ε z W A u e v * denominator κ z W A u e v = numerator κ ε z W A u e v := by
  unfold layers denominator numerator
  dsimp only
  by_cases hn : m%2=1
  · rcases even_dimension hk hε A hu hv hn e with ⟨hs,ht,hd,hx,h⟩ | ⟨hs,ht,hd,hx,h,h'⟩
    · simp only [hs,ht,hd,hx,h,hn,ite_true,zero_ne_one,ite_false,add_zero]
      ring
    simp only [hs,ht,hd,h,hn,ite_true,zero_ne_one,ite_false]
    rw [← mul_assoc _ (z⁻¹ * _),mul_comm z⁻¹ (ε*v),← mul_assoc _ (ε*v),h',
      pow_succ (z*W) (e+1)]
    convert even_twist hz hw (z^(∑ i, A i) * (z*W)^(e+1)) (ε * eta κ A u) _ hx using 1; ring
  have he : m%2=0 := by omega
  have hem : z^((∑ i, A i)+e) * W^(e+1) = z^(∑ i, A i) * (z*W)^(e+1)/z := by
    rw [pow_add,mul_pow,pow_succ z e]; field_simp
  rcases odd_dimension hk hε A hu hv he e with ⟨hs,ht,hd,hx,h⟩ | ⟨hs,ht,hd,hx,h,h'⟩
  · simp only [hs,ht,hd,hx,hn,zero_ne_one,ite_false,add_zero]
    rw [← mul_assoc _ (z⁻¹ * _),mul_comm z⁻¹ (ε*v),← mul_assoc _ (ε*v),h,
      mul_assoc (-ε * _) _ (W^_),hem]
    ring
  simp only [hs,ht,hd,h,hn,h',ite_true,ite_false]
  rw [pow_succ W (e+1),← mul_assoc _ (W^(e+1)),mul_assoc (-ε * _) _ (W^_),hem]
  convert odd_twist hz hw (z^(∑ i, A i) * (z*W)^(e+1))
    (ε * eta κ (extend A e) (extend u v)) _ hx using 1; ring

/-- Cross-multiplied statement of the coefficient comparison.
The two arrays b and u have entries χ(−αᵢ) and χ(αᵢ) respectively. -/
theorem coefficient_mul (p : Params) (hπ : p.pi = 1) (hz : p.z ≠ 0) (ht : p.T ≠ 0)
    (hk : κ^2=1) (hε : ε^2=κ) {A : Fin m → ℕ} (hA : ∀ i, A i ≤ e)
    {u b : Fin m → ℂ} {v c : ℂ} (hu : ∀ i, u i^2=1) (hv : v^2=1)
    (hb : ∀ i, p.g * b i = ε * u i) (hc : p.g * c = ε*v) :
    let W := p.z^(m+1)*p.T
    Insertion.coefficient p b c A e * denominator κ p.z W A u e v =
      numerator κ ε p.z W A u e v := by
  rw [three_layers p hπ hA hb hc]
  exact layers_closed hk hε hz (mul_ne_zero (pow_ne_zero _ hz) ht) A hu hv e

theorem coefficient_eq (p : Params) (hπ : p.pi = 1) (hz : p.z ≠ 0) (ht : p.T ≠ 0)
    (hk : κ^2=1) (hε : ε^2=κ) {A : Fin m → ℕ} (hA : ∀ i, A i ≤ e)
    {u b : Fin m → ℂ} {v c : ℂ} (hu : ∀ i, u i^2=1) (hv : v^2=1)
    (hb : ∀ i, p.g * b i = ε * u i) (hc : p.g * c = ε*v)
    (hd : denominator κ p.z (p.z^(m+1)*p.T) A u e v ≠ 0) :
    Insertion.coefficient p b c A e = formula κ ε p.z (p.z^(m+1)*p.T) A u e v :=
  (eq_div_iff hd).mpr (coefficient_mul p hπ hz ht hk hε hA hu hv hb hc)

end RamifiedSiegelSeries.Hasse
