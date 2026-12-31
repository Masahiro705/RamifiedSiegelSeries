module

public import RamifiedSiegelSeries.ThetaParity

/-!
# Uniform short representatives modulo twice an even unimodular lattice

The variance of the normalized parity sums goes to zero by Poisson
summation. Equality of the full theta series makes the bound uniform
over all lattices of a given rank in the two small weights.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.EvenUnimodular
open Finset Filter UpperHalfPlane
open scoped Classical UpperHalfPlane Topology Real

variable {k : ℕ} (L : EvenUnimodular k)

theorem total_eq {t : ℝ} (ht : 0 < t) : L.total t = (L.theta (imag t ht)).re := L.gauss_sum ht

theorem total_same (D : EvenUnimodular k) (hk : k = 4 ∨ k = 8) {t : ℝ} (ht : 0 < t) :
    L.total t = D.total t := by
  rw [L.total_eq ht,D.total_eq ht,L.theta_same D hk]

theorem total_ge_one {t : ℝ} (ht : 0 < t) : 1 ≤ L.total t := by
  simpa [total,gauss,rationalPair] using
    (L.gauss_summable ht).le_tsum (0 : L.points) (fun x _ => (gauss_pos _ _).le)

theorem total_inv (hk : 4 ∣ k) {t : ℝ} (ht : 0 < t) :
    L.total t⁻¹ = t^k * L.total t := by
  have he : imag t⁻¹ (inv_pos.mpr ht) = ModularGroup.S • imag t ht := by
    ext
    rw [modular_S_smul]
    change ((t⁻¹:ℝ):ℂ) * Complex.I = (-((t:ℂ)*Complex.I))⁻¹
    rw [Complex.ofReal_inv,inv_neg,mul_inv,Complex.inv_I,mul_neg,neg_neg]
  have hi : Complex.I ^ k = 1 := by
    obtain ⟨a,rfl⟩ := hk
    rw [pow_mul,Complex.I_pow_four,one_pow]
  rw [L.total_eq ht,L.total_eq (inv_pos.mpr ht),he,L.theta_S hk]
  change (((t:ℂ)*Complex.I)^k * _).re = _
  rw [mul_pow,hi,mul_one,← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem total_limit : Tendsto L.total atTop (𝓝 1) := by
  let f (t : ℝ) := if h : 0 < t then imag t h else UpperHalfPlane.I
  have hf : Tendsto f atTop atImInfty := by
    rw [atImInfty,tendsto_comap_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [f,ht,imag]
  have h := Complex.continuous_re.continuousAt.tendsto.comp (L.theta_limit.comp hf)
  rw [Complex.one_re] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [f,ht,L.total_eq ht]

theorem variance (hk : 4 ∣ k) {t : ℝ} (ht : 0 < t) :
    ∑ c, ((2:ℝ)^(2*k)*t^k*L.part t c - 1)^2 ≤
      (2:ℝ)^(2*k)*(L.total (2*t)⁻¹ ^ 2 - 1) := by
  let m := (2:ℝ)^(2*k)
  have hc : (Fintype.card L.Parity : ℝ) ≤ m := by
    have h := L.card_parity.2
    rw [Nat.card_eq_fintype_card] at h
    unfold m
    exact_mod_cast h
  have h₁ := L.total_ge_one (inv_pos.mpr ht)
  rw [L.total_inv hk ht] at h₁
  have h₂ : L.total (2*t)⁻¹ ^ 2 = m * (t^k)^2 * L.total (2*t)^2 := by
    rw [L.total_inv hk (by positivity),mul_pow,mul_pow,mul_pow]
    unfold m
    rw [show (2:ℝ)^(2*k) = ((2:ℝ)^k)^2 by rw [← pow_mul,mul_comm k 2]]
  have he (c) : (m*t^k*L.part t c - 1)^2 =
      (m*t^k)^2 * L.part t c ^ 2 - 2*(m*t^k) * L.part t c + 1 := by ring
  change ∑ c, (m*t^k*L.part t c - 1)^2 ≤ m * _
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,L.sum_sq_part ht,
    L.sum_part ht,sum_const,card_univ,nsmul_eq_mul,mul_one,h₂]
  have hm : 0 < m := by unfold m; positivity
  linear_combination hc + 2*m*h₁

theorem exists_time : ∃ t : ℝ, 0 < t ∧
    (2:ℝ)^(2*k)*(L.total (2*t)⁻¹ ^ 2 - 1) < 1/4 := by
  have h : Tendsto (fun s => (2:ℝ)^(2*k)*(L.total s ^ 2 - 1)) atTop (𝓝 0) := by
    simpa using (((L.total_limit.pow 2).sub_const 1).const_mul ((2:ℝ)^(2*k)))
  obtain ⟨s,hs,he⟩ := ((eventually_gt_atTop 0).and
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  exact ⟨s⁻¹/2,by positivity,by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),inv_inv]; exact he⟩


include L in
theorem exists_short_reps (hk : k = 4 ∨ k = 8) :
    ∃ B : ℕ, ∀ (D : EvenUnimodular k) (x : D.points),
      ∃ u v : D.points, rationalPair u.val u.val ≤ B ∧ v+v = x-u := by
  obtain ⟨t,ht,hv⟩ := L.exists_time
  let m := (2:ℝ)^(2*k)*t^k
  let a := -π*(t/2)
  have ha : a < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (half_pos ht)
  have hm : 0 < m := by unfold m; positivity
  have hlim : Tendsto (fun n : ℕ => m * (Real.exp (a*n) * L.total (t/2))) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg ha tendsto_natCast_atTop_atTop)
    simpa using ((hh.mul_const (L.total (t/2))).const_mul m)
  obtain ⟨B,hB⟩ := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  refine ⟨B,?_⟩
  intro D x
  let c := D.parity x
  have h := D.variance (by omega) ht
  rw [D.total_same L hk (inv_pos.mpr (by positivity))] at h
  have hpart : (m * D.part t c - 1)^2 < 1/4 := lt_of_le_of_lt
    (single_le_sum (f := fun j => (m * D.part t j - 1)^2)
      (fun _ _ => sq_nonneg _) (mem_univ c)) (h.trans_lt hv)
  have hlow : 1/2 ≤ m * D.part t c := by nlinarith
  by_contra! hnone
  have hu (u : D.Fiber c) : (B:ℝ) < (rationalPair u.val.val u.val.val:ℝ) := by
    obtain ⟨v,he⟩ := (D.parity_eq x u.val).mp u.property.symm
    exact_mod_cast (lt_of_not_ge fun h => hnone u.val v h he)
  have dub (u : D.Fiber c) : gauss t u.val.val ≤
      Real.exp (a*B) * gauss (t/2) u.val.val := by
    rw [gauss,gauss,← Real.exp_add,Real.exp_le_exp]
    have h' := mul_le_mul_of_nonpos_left (hu u).le ha.le
    unfold a at h' ⊢
    linarith
  have hs := D.gauss_summable (half_pos ht)
  have hs' := hs.subtype (fun u => D.parity u = c)
  have hup : D.part t c ≤ Real.exp (a*B) * L.total (t/2) := by
    rw [L.total_same D hk (half_pos ht)]
    refine (((D.gauss_summable ht).subtype (fun u => D.parity u = c)).tsum_le_tsum dub
      (hs'.mul_left _)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (Summable.tsum_subtype_le
      (fun u : D.points => gauss (t/2) u.val) {u | D.parity u = c}
      (fun _ => (gauss_pos _ _).le) hs)
      (Real.exp_pos _).le
  exact (not_lt.mpr (hlow.trans (mul_le_mul_of_nonneg_left hup hm.le))) hB

end RamifiedSiegelSeries.Elliptic.EvenUnimodular
