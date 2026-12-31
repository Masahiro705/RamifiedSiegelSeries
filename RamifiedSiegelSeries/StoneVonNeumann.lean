module

public import RamifiedSiegelSeries.Heisenberg

/-!
# Finite Stone–von Neumann theorem

With a nontrivial central character, a nonzero representation has a
nonzero vector fixed by the modulation subgroup. Its translates span a
copy of the Schrödinger model. Irreducibility makes that copy exhaustive,
without any dimension hypothesis on the representation space.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.FiniteFourier

open Module Finset
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {B : V →ₗ[K] V →ₗ[K] K} {ψ : AddChar K ℂ} {n : ℕ}
    {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- A sum of conjugates of the modulation average is a nonzero scalar
multiple of the identity. This produces a nonzero fixed vector. -/
theorem exists_modulation_fixed [Nontrivial E]
    (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) (π : Heis B n →* Module.End ℂ E)
    (hc : ∀ (z : K) (v : E), π ⟨0,0,z⟩ v = ψ z • v) :
    ∃ v : E, v ≠ 0 ∧ ∀ s, π ⟨0,s,0⟩ v = v := by
  let A (u : E) := ∑ s, π ⟨0,s,0⟩ u
  have hconj (y s : Fin n → V) :
      (⟨y,0,0⟩ : Heis B n) * (⟨0,s,0⟩ * ⟨-y,0,0⟩) =
      ⟨0,0,tuplePair B s y⟩ * ⟨0,s,0⟩ := by
    apply Heis.ext <;> simp [Heis.mul_def, tuplePair_symm hs s y]
    field_simp
    ring
  have hav (u : E) :
      (∑ y, π ⟨y,0,0⟩ (A (π ⟨-y,0,0⟩ u))) =
      (Fintype.card (Fin n → V) : ℂ) • u := by
    simp only [A, map_sum, ← mul_apply_eq_comp, ← map_mul, hconj]
    rw [sum_comm]
    simp only [map_mul, mul_apply_eq_comp, hc, ← Finset.sum_smul, tuple_orthogonality hp hψ]
    simp [ite_smul, ← Heis.one_def]
  obtain ⟨u,hu⟩ := exists_ne (0 : E)
  obtain ⟨w,hw⟩ : ∃ w, A w ≠ 0 := by
    by_contra! h
    have hn : (Fintype.card (Fin n → V) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact smul_ne_zero hn hu (by simpa [h] using (hav u).symm)
  refine ⟨A w,hw,fun t => ?_⟩
  unfold A
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun s => ?_
  rw [← mul_apply_eq_comp, ← map_mul]
  simp [Heis.mul_def]

/-- Send a delta function at x to the translate by −x of the given vector. -/
def schrodingerSynthesis (π : Heis B n →* Module.End ℂ E) (v : E) :
    ((Fin n → V) → ℂ) →ₗ[ℂ] E where
  toFun f := ∑ x, f x • π ⟨-x,0,0⟩ v
  map_add' f g := by simp [add_smul, sum_add_distrib]
  map_smul' c f := by simp [smul_sum, mul_smul]

theorem schrodingerSynthesis_point (π : Heis B n →* Module.End ℂ E) (v : E)
    (x : Fin n → V) : schrodingerSynthesis π v (point x) = π ⟨-x,0,0⟩ v := by
  simp [schrodingerSynthesis, point, ite_smul]

theorem schrodingerSynthesis_intertwines (h2 : (2:K) ≠ 0) (π : Heis B n →* Module.End ℂ E)
    (hc : ∀ (z : K) (v : E), π ⟨0,0,z⟩ v = ψ z • v)
    {v : E} (hfix : ∀ s, π ⟨0,s,0⟩ v = v) (a : Heis B n) (f : (Fin n → V) → ℂ) :
    schrodingerSynthesis π v (schrodinger ψ a f) = π a (schrodingerSynthesis π v f) := by
  change (∑ x, schrodinger ψ a f x • π ⟨-x,0,0⟩ v) = π a (∑ x, f x • π ⟨-x,0,0⟩ v)
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.addRight a.r) _ _ fun x => ?_
  have he : a * ⟨-(x+a.r),0,0⟩ =
      ⟨0,0,a.z + tuplePair B x a.s + tuplePair B a.r a.s / 2⟩ *
        (⟨-x,0,0⟩ * ⟨0,a.s,0⟩) := by
    apply Heis.ext <;> simp [Heis.mul_def]
    field_simp
    ring
  change _ = π a (f (x+a.r) • π ⟨-(x+a.r),0,0⟩ v)
  rw [map_smul, ← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp,
    hc, map_mul, mul_apply_eq_comp, hfix, schrodinger_apply, mul_comm, mul_smul]

/-- The finite Stone–von Neumann theorem for arbitrary nonzero irreducible
complex representations with prescribed nontrivial central character. -/
theorem stone_von_neumann [Nontrivial E]
    (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0) (π : Heis B n →* Module.End ℂ E)
    (hc : ∀ (z : K) (v : E), π ⟨0,0,z⟩ v = ψ z • v)
    (hirr : ∀ S : Submodule ℂ E, (∀ a, ∀ v ∈ S, π a v ∈ S) → S ≠ ⊥ → S = ⊤) :
    ∃ T : ((Fin n → V) → ℂ) ≃ₗ[ℂ] E, ∀ a : Heis B n, ∀ f, T (schrodinger ψ a f) = π a (T f) := by
  obtain ⟨v,hv,hfix⟩ := exists_modulation_fixed hs hp h2 hψ π hc
  let T := schrodingerSynthesis π v
  have he : ∀ a f, T (schrodinger ψ a f) = π a (T f) :=
    schrodingerSynthesis_intertwines h2 π hc hfix
  have h0 : T (point 0) ≠ 0 := by
    simpa [T, schrodingerSynthesis_point, ← Heis.one_def] using hv
  have hk : LinearMap.ker T = ⊥ := by
    by_contra h
    have hs' : LinearMap.ker T = ⊤ := by
      refine schrodinger_irreducible hp hψ _ ?_ h
      intro a f hf
      rw [LinearMap.mem_ker, he, LinearMap.mem_ker.mp hf, map_zero]
    exact h0 (LinearMap.mem_ker.mp (by rw [hs']; trivial))
  have hr : LinearMap.range T = ⊤ := by
    apply hirr
    · rintro a _ ⟨f,rfl⟩
      exact ⟨_,he a f⟩
    · intro h
      have ht : T (point 0) ∈ LinearMap.range T := ⟨_,rfl⟩
      exact h0 (by simpa [h] using ht)
  exact ⟨LinearEquiv.ofBijective T ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hr⟩, he⟩

/-- Any two nonzero irreducible representations with the same nontrivial
central character are equivalent, even across different universes. -/
theorem stone_von_neumann_unique [Nontrivial E]
    {F : Type*} [AddCommGroup F] [Module ℂ F] [Nontrivial F]
    (hs : ∀ x y, B x y = B y x) (hp : Function.Surjective B.flip)
    (h2 : (2:K) ≠ 0) (hψ : ψ ≠ 0)
    (π : Heis B n →* Module.End ℂ E) (σ : Heis B n →* Module.End ℂ F)
    (hc : ∀ (z : K) (v : E), π ⟨0,0,z⟩ v = ψ z • v)
    (hd : ∀ (z : K) (v : F), σ ⟨0,0,z⟩ v = ψ z • v)
    (hπ : ∀ S : Submodule ℂ E, (∀ a, ∀ v ∈ S, π a v ∈ S) → S ≠ ⊥ → S = ⊤)
    (hσ : ∀ S : Submodule ℂ F, (∀ a, ∀ v ∈ S, σ a v ∈ S) → S ≠ ⊥ → S = ⊤) :
    ∃ T : E ≃ₗ[ℂ] F, ∀ a : Heis B n, ∀ v, T (π a v) = σ a (T v) := by
  obtain ⟨P,hP⟩ := stone_von_neumann hs hp h2 hψ π hc hπ
  obtain ⟨Q,hQ⟩ := stone_von_neumann hs hp h2 hψ σ hd hσ
  refine ⟨P.symm.trans Q,fun a v => ?_⟩
  obtain ⟨f,rfl⟩ := P.surjective v
  rw [← hP, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hQ]

end RamifiedSiegelSeries.FiniteFourier
