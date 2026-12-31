module

public import RamifiedSiegelSeries.FlagIndependenceHeight

/-!
# Recovering a parabolic coefficient by a torus limit

A single convergent Eisenstein sum at the initial point dominates every
scaled term on the ray. This gives the coefficient at the chosen coset
for every complex parameter of absolute convergence with positive real part.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.CuspLimit
open Matrix Finset Filter Topology Complex

variable {n : ℕ} (γ : Sp n ℤ) {s : ℂ}

def ray (t : ℕ) := realSp γ⁻¹ * torus n t

theorem vol_translate (δ β : Sp n ℤ) (g : Sp n ℝ) :
    volSq δ (realSp β * g) = volSq (δ*β) g := by
  have he : lower δ (realSp β * g) = lower (δ * β) g := by
    change ((realSp δ).val * ((realSp β).val * g.val)).submatrix _ _ =
      (((Int.castRingHom ℝ).mapMatrix (δ.val * β.val)) * g.val).submatrix _ _
    rw [map_mul,Matrix.mul_assoc]
    rfl
  rw [volSq,volSq,he]

theorem coset_majorant (h : Summable (fun v : oriented n =>
    summand (metric (realSp γ⁻¹)) s v.val)) :
    Summable (fun c : Coset n => volSq (c.out*γ⁻¹) 1 ^ (-s.re)) := by
  let f : Coset n → oriented n := fun c => ⟨plucker c.out,c.out,rfl⟩
  have hi : Function.Injective f := by
    intro c d he
    have hcd := (coset_iff c.out d.out).mpr (.inl (congrArg Subtype.val he).symm)
    simpa using hcd
  refine ((h.comp_injective hi).mul_left ((n.factorial:ℂ)^s)).norm.congr fun c => ?_
  change ‖(n.factorial:ℂ)^s * summand (metric (realSp γ⁻¹)) s (plucker c.out)‖ = _
  rw [metric_term,norm_cpow_eq_rpow_re_of_pos (volSq_pos _ _),neg_re,← vol_translate,mul_one]

theorem coset_limit (hs : 0 < s.re)
    (h : Summable (fun v : oriented n => summand (metric (realSp γ⁻¹)) s v.val))
    (W : Coset n → ℂ) (hw : ∀ c, ‖W c‖ ≤ 1) :
    Tendsto (fun t => (scale n t : ℂ)^(-s) *
      ∑' c : Coset n, W c * (volSq c.out (ray γ t):ℂ)^(-s))
        atTop (𝓝 (W (Quotient.mk _ γ))) := by
  classical
  let A := fun t (c : Coset n) => scale n t * volSq (c.out*γ⁻¹) (torus n t)
  have hpos (t) (c : Coset n) : 0 < A t c := mul_pos (scale_pos n t) (volSq_pos _ _)
  let F := fun t (c : Coset n) => W c * (A t c:ℂ)^(-s)
  let G := fun c : Coset n => if c = Quotient.mk _ γ then W c else 0
  have H (c : Coset n) : Tendsto (fun t => F t c) atTop (𝓝 (G c)) := by
    have hc : c = Quotient.mk _ γ ↔ (c.out*γ⁻¹).val.toBlocks₂₁ = 0 := by
      rw [← plucker_eq_or_neg_iff,← coset_iff,Quotient.out_eq,eq_comm]
    by_cases he : c = Quotient.mk _ γ
    · simp only [F,A,scaled_parabolic _ (hc.mp he),ofReal_one,one_cpow,mul_one,G,ite_eq_left he]
      exact tendsto_const_nhds
    have ht : Tendsto (fun t => (A t c:ℂ)^(-s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_cpow_eq_rpow_re_of_pos (hpos _ _),neg_re]
      exact (tendsto_rpow_neg_atTop hs).comp (scaled_tendsto (mt hc.mpr he))
    simpa only [F,G,ite_eq_right he,mul_zero] using ht.const_mul (W c)
  have HB : ∀ᶠ t in atTop, ∀ c : Coset n, ‖F t c‖ ≤ volSq (c.out*γ⁻¹) 1 ^ (-s.re) := by
    refine Eventually.of_forall fun t c => ?_
    unfold F
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw c)).trans ?_
    rw [norm_cpow_eq_rpow_re_of_pos (hpos t c),neg_re]
    exact Real.rpow_le_rpow_of_nonpos (volSq_pos _ _) (scaled_ge _ _) (neg_nonpos.mpr hs.le)
  have ht := tendsto_tsum_of_dominated_convergence (f := F) (g := G)
    (coset_majorant γ h) H HB
  have hg : (∑' c, G c) = W (Quotient.mk _ γ) := by simp [G]
  rw [hg] at ht
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← tsum_mul_left]
  refine tsum_congr fun c => ?_
  unfold F A ray
  rw [vol_translate,ofReal_mul,ofReal_mul_cpow (scale_pos _ _).le,mul_left_comm]

end RamifiedSiegelSeries.Spherical.CuspLimit
