module

public import RamifiedSiegelSeries.GlobalCompareMove

/-!
# The genus-two Plücker image on a split integral quadric

The isotropic equation eliminates the sixth alternating minor. The five
remaining coordinates give an injective map to AE + B² + CD = 0.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.Quadric
open Matrix

abbrev Index := Fin 2 ⊕ Fin 2

def pos (i j : Index) : Choice 2 := fun k => if k = 0 then i else j

def minor (v : oriented 2) (i j : Index) := v.val (pos i j)

def A (v : oriented 2) := minor v (.inl 0) (.inl 1)
def B (v : oriented 2) := minor v (.inl 0) (.inr 0)
def C (v : oriented 2) := minor v (.inl 0) (.inr 1)
def D (v : oriented 2) := minor v (.inl 1) (.inr 0)
def E (v : oriented 2) := minor v (.inr 0) (.inr 1)

theorem minor_eq (γ : Sp 2 ℤ) (i j : Index) :
    minor ⟨plucker γ,γ,rfl⟩ i j =
      γ.val (.inr 0) i * γ.val (.inr 1) j - γ.val (.inr 0) j * γ.val (.inr 1) i := by
  simp [minor,plucker,Matrix.det_fin_two,pos]

theorem diag (v : oriented 2) (i : Index) : minor v i i = 0 := by
  obtain ⟨_,γ,rfl⟩ := v
  rw [minor_eq,sub_self]

theorem skew (v : oriented 2) (i j : Index) : minor v j i = -minor v i j := by
  obtain ⟨_,γ,rfl⟩ := v
  rw [minor_eq,minor_eq,neg_sub]

theorem eliminated (v : oriented 2) : minor v (.inl 1) (.inr 1) = -B v := by
  obtain ⟨_,γ,rfl⟩ := v
  have h := congrArg (fun M => M 0 1) (Comparison.rows_isotropic γ)
  simp [Comparison.rows,J,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,
    Matrix.one_apply] at h
  rw [B,minor_eq,minor_eq]
  linarith

theorem equation (v : oriented 2) : A v * E v + B v ^ 2 + C v * D v = 0 := by
  rw [sq]
  conv_lhs => lhs; rhs; rhs; rw [← neg_neg (B v),← eliminated]
  obtain ⟨_,γ,rfl⟩ := v
  simp only [A,B,C,D,E,minor_eq]
  ring

theorem ext {v w : oriented 2} (ha : A v = A w) (hb : B v = B w)
    (hc : C v = C w) (hd : D v = D w) (he : E v = E w) : v = w := by
  have h (i j : Index) : minor v i j = minor w i j := by
    have hh : minor v (.inl 1) (.inr 1) = minor w (.inl 1) (.inr 1) := by
      rw [eliminated,eliminated,hb]
    unfold A at ha
    unfold B at hb
    unfold C at hc
    unfold D at hd
    unfold E at he
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      first | assumption | rw [diag,diag] | rw [skew v,skew w]; congr 1
  apply Subtype.ext
  funext u
  have he' : pos (u 0) (u 1) = u := by
    funext i
    fin_cases i <;> simp [pos]
  rw [← he']
  exact h _ _

theorem injective : Function.Injective (fun v : oriented 2 => (A v,B v,C v,D v,E v)) := by
  intro v w h
  simp only [Prod.mk.injEq] at h
  exact ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end RamifiedSiegelSeries.Spherical.Quadric
