module

public import RamifiedSiegelSeries.DifferenceDigit

/-! # Factorization on a shell of fixed denominator -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Finset Insertion
open scoped Classical

variable {m : ℕ}

section Finite
variable {R : Type*} [CommRing R] [Fintype R]

theorem shearFactor_prod (ψ : AddChar R ℂ) (b : Fin m → R) (x : R)
    (D : Type*) [Fintype D] (ι : D → R) (hi : Function.Injective ι)
    (hr : ∀ y, x ∣ y ↔ ∃ z, ι z = y) :
    shearFactor ψ b x = (Fintype.card D : ℂ)^m *
      ∏ i, ((∑ z : R, ψ (-(b i*x)*z^2)) / (Fintype.card R : ℂ)) := by
  have hc : (∑ y : Fin m → R, if ∀ i, x ∣ y i then (1:ℂ) else 0) =
      (Fintype.card D : ℂ)^m := by
    have e : (∑ _ : Fin m → D, (1:ℂ)) = (Fintype.card D : ℂ)^m := by
      simp
    rw [← e]
    symm
    refine Fintype.sum_of_injective (fun v : Fin m → D => ι ∘ v)
      (fun _ _ h => funext fun i => hi (congrFun h i)) _ _ ?_ ?_
    · intro y hy
      refine ite_eq_right fun h => hy ?_
      choose z hz using fun i => (hr _).mp (h i)
      exact ⟨z,funext hz⟩
    · intro v
      exact (ite_eq_left fun i => (hr _).mpr ⟨v i,rfl⟩).symm
  have hp (v : Fin m → R) : ψ (phaseShift b x 0 v) = ∏ i, ψ (-(b i*x)*v i^2) := by
    simp only [phaseShift, Pi.zero_apply, mul_zero, zero_mul, zero_add, ← mul_assoc, neg_mul]
    generalize (univ : Finset (Fin m)) = s
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
  simp_rw [shearFactor,hc,hp,prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,
    Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_div_assoc]

end Finite

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F] {π : O}
    {ψ : AddChar F ℂ} {χ : F → ℂ} [IsDomain O] [IsDiscreteValuationRing O]
    {p : Params} {k n : ℕ} {a : O}

theorem pivotValue_layer [IsFractionRing O F] (hp : Irreducible π) (hχ : TameQuadratic π χ)
    (hk : k+1 ≤ n) (ha : IsUnit a) :
    pivotValue π χ n (residue π n (π^(n-(k+1))*a)) =
      (χ (algebraMap O F π))⁻¹ ^ (k+1) * χ (algebraMap O F a) := by
  let A := Quotient.out (residue π n (π^(n-(k+1))*a))
  have he : residue π n A = residue π n (π^(n-(k+1))*a) := Ideal.Quotient.mk_out _
  obtain ⟨b,hb⟩ := (residue_eq_iff _ _ _ _).mp he
  have hn : π^n = π^(n-(k+1)) * π^(k+1) := by rw [← pow_add,Nat.sub_add_cancel hk]
  have ht : A = π^(n-(k+1)) * (π^(k+1)*b+a) := by
    rw [sub_eq_iff_eq_add.mp hb,hn,mul_add,mul_assoc]
  have hd : residue π 1 (π^(k+1)*b+a) = residue π 1 a := by
    rw [residue_eq_iff,add_sub_cancel_right,pow_one]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hu := unit_of_first_ne hp (hd.trans_ne (first_ne_of_unit hp ha))
  have hm : algebraMap O F π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hp.ne_zero
  change χ (_ * algebraMap O F A) = _
  rw [ht, ← map_pow,hn,map_mul,map_mul,mul_inv_rev,mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne_zero |> (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr),
    map_pow,hχ.1,hχ.map_inv (pow_ne_zero _ hm), hχ.map_pow,inv_pow,
    ← hχ.residue_apply hp hu,hd,hχ.residue_apply hp ha]

theorem layer_product (p : Params) (hz : p.z ≠ 0) (A : Fin m → ℕ) (u : Fin m → ℂ)
    (k : ℕ) (hA : ∀ i, A i ≤ k) (w : ℂ) :
    (p.q ^ k) ^ m *
      (∏ i, (p.z⁻¹)^(k-A i) * (if (k-A i)%2 = 1 then p.g * (u i*w) else 1)) *
      ((p.pi*p.T)^k * w) * p.q ^ k =
      Insertion.P p A u k * w ^ (Insertion.r A k + 1) := by
  have hi (i : Fin m) : (if (k-A i)%2 = 1 then p.g * (u i*w) else 1) =
      (if (k-A i)%2 = 1 then p.g*u i else 1) *
        w ^ (if (k-A i)%2 = 1 then 1 else 0 : ℕ) := by
    split <;> simp [mul_assoc]
  have hn : (∑ i, (k - A i)) + (∑ i, A i) = k*m := by
    rw [← sum_add_distrib]
    have h (i : Fin m) := Nat.sub_add_cancel (hA i)
    simp [h,mul_comm]
  have he : (p.q ^ k) ^ m * (p.z⁻¹) ^ (∑ i, (k-A i)) * p.q ^ k =
      p.z ^ ((∑ i, A i) + k*(m+2)) := by
    rw [Params.q, ← pow_mul, ← pow_mul, ← pow_mul, inv_pow, mul_right_comm, ← pow_add,
      ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hz), ← pow_add]
    congr 1
    rw [Nat.mul_add k, ← add_assoc]
    omega
  simp_rw [hi, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [Insertion.P, Insertion.r, pow_succ w, ← he]
  ring

end RamifiedSiegelSeries.Local
