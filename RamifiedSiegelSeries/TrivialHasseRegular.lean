module

public import RamifiedSiegelSeries.TrivialHasseBlocks
public import RamifiedSiegelSeries.HasseCoefficient

/-!
# The trivial-character coefficient without auxiliary Gauss factors

The two functions below are polynomials in W, including at all points
where Gunji's quotient has a removable singularity. Here n=m+1,
D is the valuation of the determinant in dimension m, z²=q, and
W = z^n T, R = z W. For each χ the values are 0, 1 or −1.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse.Trivial
open Insertion

variable {m e : ℕ} {κ ε z W : ℂ}

def evenFactor (z W χ : ℂ) : ℂ :=
  if χ = 0 then 1-W^2 else χ*z⁻¹*((z*W)^2-1) + z*W*(1-(z^2)⁻¹)

def oddFactor (z W χ : ℂ) : ℂ :=
  if χ = 0 then z⁻¹*((z*W)^2-1) else χ*(1-W^2) + z*W*(1-(z^2)⁻¹)

def regular (κ z W : ℂ) (A : Fin m → ℕ) (u : Fin m → ℂ) (e : ℕ) (v : ℂ) : ℂ :=
  z^(∑ i, A i) * (z*W)^(e+1) *
    if m%2=1 then
      zeta κ A u * evenFactor z W (discValue κ (extend A e) (extend u v))
    else
      zeta κ (extend A e) (extend u v) * oddFactor z W (discValue κ A u)

private def layers (ε z W : ℂ) (A : Fin m → ℕ) (u : Fin m → ℂ) (e : ℕ) (v : ℂ) : ℂ :=
  z^(∑ i, A i) * (z*W)^(e+1) * (
    block ε A u e *
      (if (count A e+1)%2=1 then 1-W^2 else z⁻¹*(ε*v)*((z*W)^2-1)) +
    z*W * block ε A u (e+1) * (if (count A (e+1)+1)%2=1 then 1-(z^2)⁻¹ else 0))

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
    Local.Trivial.stepCoefficient p b c A e = layers ε p.z (p.z^(m+1)*p.T) A u e v := by
  have hA' (i) : A i ≤ e+1 := (hA i).trans (Nat.le_succ _)
  have hW : p.q^(m+1)*p.T^2 = (p.z^(m+1)*p.T)^2 := by
    rw [Params.q,← pow_mul,Nat.mul_comm,pow_mul,mul_pow]
  have hR : p.q^(m+2)*p.T^2 = (p.z*(p.z^(m+1)*p.T))^2 := by
    rw [pow_succ',mul_assoc,hW,mul_pow p.z]; rfl
  rw [Local.Trivial.stepCoefficient,factor_P p hπ hA hu,factor_P p hπ hA' hu,
    parity_count hA,parity_count hA',layers,hW,hR,Insertion.L,mul_assoc _ p.g c,hv,
    Insertion.U,Params.q,pow_succ (p.z*(p.z^(m+1)*p.T)) (e+1)]
  ring

private theorem layers_regular (hk : κ^2=1) (hε : ε^2=κ)
    (A : Fin m → ℕ) {u : Fin m → ℂ} {v : ℂ} (hu : ∀ i, u i^2=1) (hv : v^2=1) (e : ℕ) :
    layers ε z W A u e v = regular κ z W A u e v := by
  unfold layers regular
  congr 1
  by_cases hn : m%2=1
  · rw [ite_eq_left hn,evenFactor]
    rcases even_dimension hk hε A hu hv hn e with ⟨hs,ht,hd,hx,h⟩ | ⟨hs,ht,hd,hx,h,h'⟩
    · rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left hx,h]
      ring
    have hn' : discValue κ (extend A e) (extend u v) ≠ 0 := by intro he; simp [he] at hx
    rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right hn',h]
    linear_combination z⁻¹*((z*W)^2-1)*h'
  rw [ite_eq_right hn,oddFactor]
  rcases odd_dimension hk hε A hu hv (by omega) e with ⟨hs,ht,hd,hx,h⟩ | ⟨hs,ht,hd,hx,h,h'⟩
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hx]
    linear_combination z⁻¹*((z*W)^2-1)*h
  have hn' : discValue κ A u ≠ 0 := by intro he; simp [he] at hx
  rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_right hn',h,h']
  ring

theorem coefficient_regular (p : Params) (hπ : p.pi = 1)
    (hk : κ^2=1) (hε : ε^2=κ) {A : Fin m → ℕ} (hA : ∀ i, A i ≤ e)
    {u b : Fin m → ℂ} {v c : ℂ} (hu : ∀ i, u i^2=1) (hv : v^2=1)
    (hb : ∀ i, p.g * b i = ε * u i) (hc : p.g * c = ε*v) :
    Local.Trivial.stepCoefficient p b c A e =
      regular κ p.z (p.z^(m+1)*p.T) A u e v := by
  rw [three_layers p hπ hA hb hc]
  exact layers_regular hk hε A hu hv e

end RamifiedSiegelSeries.Hasse.Trivial
