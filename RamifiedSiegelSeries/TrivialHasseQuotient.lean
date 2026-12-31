module

public import RamifiedSiegelSeries.TrivialHasseRegular

/-!
# Removing the apparent poles in Gunji's Theorem 4.1

For dimension n=m+1 the two exponents are e+2−a_N and e+2−a_{N₀}.
The character vanishes exactly when the corresponding a equals one.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Hasse.Trivial

variable {z W x : ℂ} {a : ℕ}

private lemma even_disc (hz : z ≠ 0) (hw : W ≠ 0) (hx : x^2 = 1) :
    evenFactor z W x * (1-x*W) = z*W * (1-W^2) * (1-x/(z*(z*W))) := by
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  rw [evenFactor,ite_eq_right hn]
  field_simp
  ring_nf
  simp only [hx]
  ring

private lemma odd_disc (hz : z ≠ 0) (hw : W ≠ 0) (hx : x^2 = 1) :
    oddFactor z W x * (1-x*(z*W)) = -W/z * (1-(z*W)^2) * (1-x*z/W) := by
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  rw [oddFactor,ite_eq_right hn]
  field_simp
  ring_nf
  simp only [hx]
  ring

def CharParity (a : ℕ) (x : ℂ) : Prop :=
  (a=0 ∧ x^2=1) ∨ (a=1 ∧ x=0)

theorem even_closed (hz : z ≠ 0) (hw : W ≠ 0) (hx : CharParity a x) (e : ℕ) :
    (z*W)^(e+1) * evenFactor z W x * (1-x*W) =
      (z*W)^(e+2-a) * (1-W^2) * (1-x/(z*(z*W))) := by
  rcases hx with ⟨rfl,hx⟩|⟨rfl,rfl⟩
  · rw [mul_assoc,even_disc hz hw hx,Nat.sub_zero,pow_succ _ (e+1)]
    ring
  simp [evenFactor]

theorem odd_closed (hz : z ≠ 0) (hw : W ≠ 0) (hx : CharParity a x) (e : ℕ) :
    (z*W)^(e+1) * oddFactor z W x * (1-x*(z*W)) =
      -(z^e) * W^(e+2-a) * (1-(z*W)^2) * (1-x*z/W) := by
  rcases hx with ⟨rfl,hx⟩|⟨rfl,rfl⟩
  · rw [mul_assoc,odd_disc hz hw hx,Nat.sub_zero,pow_succ W (e+1),mul_pow,pow_succ z]
    field_simp
  simp only [oddFactor,ite_true,zero_mul,zero_div,sub_zero,mul_one,show e+2-1=e+1 by omega,
    mul_pow z W (e+1),pow_succ z e]
  field_simp
  ring

end RamifiedSiegelSeries.Hasse.Trivial
