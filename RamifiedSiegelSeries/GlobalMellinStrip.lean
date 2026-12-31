module

public import RamifiedSiegelSeries.GlobalLevel

/-! # Uniform vertical strip bound for the regularized binary Epstein integral -/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Real Complex MeasureTheory Set Filter
open scoped UpperHalfPlane Topology
variable (z : ℍ)

private theorem theta_pos {t : ℝ} (ht : 0 < t) :
    ∃ y : ℝ, 0 ≤ y ∧ theta z t - 1 = (y:ℂ) := by
  refine ⟨∑' v : Coord, if v = 0 then 0 else gauss z t v,tsum_nonneg ?_,?_⟩
  · intro v
    split
    · exact le_rfl
    exact (Real.exp_pos _).le
  rw [← (theta_sub z ht).tsum_eq,ofReal_tsum]
  apply tsum_congr
  intro v
  split <;> simp

private theorem modif_pos {t : ℝ} (ht : 0 < t) :
    ∃ y : ℝ, 0 ≤ y ∧ (thetaPair z).f_modif t = (y:ℂ) := by
  rcases lt_trichotomy t 1 with h|h|h
  · obtain ⟨y,hy,he⟩ := theta_pos z (one_div_pos.mpr ht)
    rw [theta_inversion z ht] at he
    refine ⟨y/t,div_nonneg hy ht.le,?_⟩
    simp [WeakFEPair.f_modif,thetaPair,Set.indicator,ht,h,not_lt.mpr h.le,
      Real.rpow_neg_one,← he]
    field_simp
  · exact ⟨0,le_rfl,by simp [h,WeakFEPair.f_modif]⟩
  · simpa [WeakFEPair.f_modif,thetaPair,Set.indicator,h,not_lt.mpr h.le] using theta_pos z ht

private def integrand (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s-1) • (thetaPair z).f_modif t

private theorem int_integrand (s : ℂ) : IntegrableOn (integrand z s) (Ioi 0) :=
  ((thetaPair z).isStrongFEPair_toStrongFEPair.hasMellin s).1

private theorem real_integrand (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (integrand z x t).re = t^(x-1) * ‖(thetaPair z).f_modif t‖ := by
  obtain ⟨y,hy,he⟩ := modif_pos z ht
  rw [integrand,he,smul_eq_mul,← ofReal_one,← ofReal_sub,← ofReal_cpow ht.le,
    ← ofReal_mul,ofReal_re,norm_real,Real.norm_eq_abs,abs_of_nonneg hy]

theorem regular_reflection (s : ℂ) :
    (thetaPair z).Λ₀ (1-s) = (thetaPair z).Λ₀ s := by
  have he : (thetaPair z).symm = thetaPair z := by
    unfold thetaPair WeakFEPair.symm
    congr 1
    simp
  have h := (thetaPair z).functional_equation₀ s
  rw [he] at h
  simpa [thetaPair] using h

/-- The right endpoint controls the whole strip. The constant is independent
of the binary form, including along degenerating sequences of shapes. -/
theorem regular_strip {s : ℂ} {m : ℝ} (hl : 1-m ≤ s.re) (hr : s.re ≤ m) :
    ‖(thetaPair z).Λ₀ s‖ ≤ 2 * ((thetaPair z).Λ₀ m).re := by
  have hi (x : ℝ) : Integrable (integrand z x) (volume.restrict (Ioi 0)) :=
    int_integrand z x
  have hc (x : ℝ) : (∫ t in Ioi (0:ℝ), RCLike.re (integrand z x t)) =
      ((thetaPair z).Λ₀ x).re := integral_re (hi x)
  have h := norm_integral_le_of_norm_le (f := integrand z s)
    ((hi m).re.add (hi (1-m)).re) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      simp only [Pi.add_apply,RCLike.re_to_complex,real_integrand z _ ht']
      rw [integrand,norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos ht',sub_re,one_re,
        ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rcases le_total 1 t with ht1|ht1
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
          (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_ge ht' ht1 (by linarith)))
  simp only [Pi.add_apply] at h
  rw [integral_add (hi m).re (hi (1-m)).re,hc,hc,ofReal_sub,ofReal_one,
    regular_reflection,← two_mul] at h
  exact h

end RamifiedSiegelSeries.Elliptic
