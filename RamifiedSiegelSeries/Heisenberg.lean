module

public import RamifiedSiegelSeries.FiniteFourierProjector

/-!
# The Heisenberg group and the Schrödinger model

The tuple pairing is the one in the finite Fourier transform. The
representation is a monoid homomorphism into complex linear endomorphisms.
Orthogonality of the modulations supplies all point projections.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier
open Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n : ℕ}

def tuplePair (B : V →ₗ[K] V →ₗ[K] K) (x y : Fin n → V) : K :=
  ∑ i, B (x i) (y i)

theorem tuplePair_symm (hs : ∀ x y, B x y = B y x) (x y : Fin n → V) :
    tuplePair B x y = tuplePair B y x :=
  sum_congr rfl (fun _ _ => hs _ _)

@[simp] theorem tuplePair_add_left (x y s : Fin n → V) :
    tuplePair B (x+y) s = tuplePair B x s + tuplePair B y s := by
  simp [tuplePair, sum_add_distrib]

@[simp] theorem tuplePair_add_right (x s t : Fin n → V) :
    tuplePair B x (s+t) = tuplePair B x s + tuplePair B x t := by
  simp [tuplePair, sum_add_distrib]

@[simp] theorem tuplePair_zero_left (s : Fin n → V) : tuplePair B 0 s = 0 := by
  simp [tuplePair]

@[simp] theorem tuplePair_zero_right (x : Fin n → V) : tuplePair B x 0 = 0 := by
  simp [tuplePair]

@[simp] theorem tuplePair_neg_left (x s : Fin n → V) :
    tuplePair B (-x) s = -tuplePair B x s := by
  simp [tuplePair, sum_neg_distrib]

@[simp] theorem tuplePair_neg_right (x s : Fin n → V) :
    tuplePair B x (-s) = -tuplePair B x s := by
  simp [tuplePair, sum_neg_distrib]

/-- The central coordinate records the cocycle of the alternating form. -/
@[ext] structure Heis (B : V →ₗ[K] V →ₗ[K] K) (n : ℕ) where
  r : Fin n → V
  s : Fin n → V
  z : K

instance : Mul (Heis B n) where
  mul a b := ⟨a.r+b.r, a.s+b.s, a.z+b.z+(tuplePair B a.r b.s - tuplePair B b.r a.s)/2⟩

instance : One (Heis B n) := ⟨⟨0,0,0⟩⟩

instance : Inv (Heis B n) := ⟨fun a => ⟨-a.r,-a.s,-a.z⟩⟩

theorem Heis.one_def : (1 : Heis B n) = ⟨0,0,0⟩ := rfl

theorem Heis.inv_def (a : Heis B n) : a⁻¹ = ⟨-a.r,-a.s,-a.z⟩ := rfl

theorem Heis.mul_def (a b : Heis B n) :
    a * b = ⟨a.r+b.r, a.s+b.s, a.z+b.z+(tuplePair B a.r b.s - tuplePair B b.r a.s)/2⟩ :=
  rfl

instance : Group (Heis B n) where
  mul_assoc a b c := by
    apply Heis.ext <;> simp [Heis.mul_def,add_assoc]
    ring
  one_mul a := by apply Heis.ext <;> simp [Heis.mul_def, Heis.one_def]
  mul_one a := by apply Heis.ext <;> simp [Heis.mul_def, Heis.one_def]
  inv_mul_cancel a := by apply Heis.ext <;> simp [Heis.mul_def, Heis.one_def, Heis.inv_def]

/-- Schrödinger action with the positive modulation convention. -/
def schrodinger (ψ : AddChar K ℂ) (a : Heis B n) :
    Module.End ℂ ((Fin n → V) → ℂ) where
  toFun f x := ψ (a.z + tuplePair B x a.s + tuplePair B a.r a.s / 2) * f (x+a.r)
  map_add' f g := by funext x; simp [mul_add]
  map_smul' c f := by funext x; simp [mul_left_comm]

theorem schrodinger_apply (ψ : AddChar K ℂ) (a : Heis B n) (f : (Fin n → V) → ℂ)
    (x : Fin n → V) :
    schrodinger ψ a f x = ψ (a.z + tuplePair B x a.s + tuplePair B a.r a.s / 2) * f (x+a.r) :=
  rfl

theorem schrodinger_mul (h2 : (2:K) ≠ 0) (ψ : AddChar K ℂ) (a b : Heis B n) :
    schrodinger ψ (a*b) = schrodinger ψ a * schrodinger ψ b := by
  apply LinearMap.ext
  intro f
  funext x
  rw [mul_apply_eq_comp, schrodinger_apply, schrodinger_apply, schrodinger_apply,
    ← mul_assoc, ← AddChar.map_add_eq_mul, Heis.mul_def]
  simp only [tuplePair_add_left, tuplePair_add_right, add_assoc]
  congr 2
  field_simp
  ring

def rho (h2 : (2:K) ≠ 0) (ψ : AddChar K ℂ) : Heis B n →* Module.End ℂ ((Fin n → V) → ℂ) where
  toFun := schrodinger ψ
  map_one' := by
    apply LinearMap.ext
    intro f
    funext x
    change schrodinger ψ (⟨0,0,0⟩ : Heis B n) f x = f x
    simp [schrodinger_apply, AddChar.map_zero_eq_one]
  map_mul' := schrodinger_mul h2 ψ

variable [Fintype V]

theorem tuple_orthogonality (hp : Function.Surjective B.flip) (hψ : ψ ≠ 0) (x : Fin n → V) :
    ∑ s : Fin n → V, ψ (tuplePair B x s) =
      if x = 0 then (Fintype.card (Fin n → V) : ℂ) else 0 := by
  split_ifs with hx
  · simp [hx, AddChar.map_zero_eq_one]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one K (show x i ≠ 0 from hi)
  obtain ⟨v, rfl⟩ := hp f
  change B (x i) v = 1 at hf
  obtain ⟨a, ha⟩ : ∃ a, ψ a ≠ 1 := by
    by_contra! he
    exact hψ (AddChar.ext _ _ he)
  let t : Fin n → V := Pi.single i (a • v)
  have ht : tuplePair B x t = a := by
    unfold tuplePair
    rw [sum_eq_single i]
    · simp [t, hf]
    · intro j _ hj
      simp [t, hj]
    simp
  apply Local.vanish_of_translation _ (Equiv.addLeft t) ha
  intro s
  change ψ (tuplePair B x (t+s)) = _
  rw [tuplePair_add_right, ht, AddChar.map_add_eq_mul]

def point (y : Fin n → V) (x : Fin n → V) : ℂ := if x = y then 1 else 0

/-- Weighted modulation sums select precisely one value of the input. -/
theorem modulation_select (hp : Function.Surjective B.flip) (hψ : ψ ≠ 0)
    (f : (Fin n → V) → ℂ) (y : Fin n → V) :
    (∑ s : Fin n → V, ψ (-tuplePair B y s) • schrodinger ψ (⟨0,s,0⟩ : Heis B n) f) =
      ((Fintype.card (Fin n → V) : ℂ) * f y) • point y := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, schrodinger_apply, tuplePair_zero_left,
    zero_div, zero_add, add_zero, ← mul_assoc, ← AddChar.map_add_eq_mul,
    ← tuplePair_neg_left, ← tuplePair_add_left, ← sum_mul, tuple_orthogonality hp hψ]
  by_cases h : x = y
  · simp [h,point]
  simp [point,h,show -y+x ≠ 0 by simpa [neg_add_eq_sub, sub_eq_zero] using h]

/-- Irreducibility for every perfect pairing and nontrivial additive character. -/
theorem schrodinger_irreducible (hp : Function.Surjective B.flip) (hψ : ψ ≠ 0)
    (S : Submodule ℂ ((Fin n → V) → ℂ))
    (hS : ∀ a : Heis B n, ∀ f ∈ S, schrodinger ψ a f ∈ S) (hne : S ≠ ⊥) :
    S = ⊤ := by
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hf'
  let c := (Fintype.card (Fin n → V) : ℂ) * f y
  have hc : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hy
  have hv : c • point y ∈ S := by
    rw [show c = _ from rfl, ← modulation_select hp hψ f y]
    exact S.sum_mem fun s _ => S.smul_mem _ (hS _ f hf)
  have hy' : point y ∈ S := by
    simpa [smul_smul, inv_mul_cancel₀ hc] using S.smul_mem c⁻¹ hv
  have hall (z : Fin n → V) : point z ∈ S := by
    have he : schrodinger ψ (⟨y-z,0,0⟩ : Heis B n) (point y) = point z := by
      funext x
      simp [schrodinger_apply, point, AddChar.map_zero_eq_one, ← add_sub_assoc,
        sub_eq_iff_eq_add, add_comm y]
    rw [← he]
    exact hS _ _ hy'
  apply Submodule.eq_top_iff'.mpr
  intro g
  have he : g = ∑ z, g z • point z := by
    funext x
    simp [point]
  rw [he]
  exact S.sum_mem fun z _ => S.smul_mem _ (hall z)

end RamifiedSiegelSeries.FiniteFourier
