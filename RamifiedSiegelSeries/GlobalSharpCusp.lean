module

public import RamifiedSiegelSeries.GlobalSharpConvergence
public import Mathlib.GroupTheory.Index

/-!
# The sharp abscissa on each finite-index cusp

The image of wΓ in the matrix quotient covers the whole quotient after
finitely many right translations. Under each such translation the
denominator changes by bounded factors, via the positive Plücker metric.
The argument needs neither congruence nor normality of Γ.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix Metric

variable {n : ℕ}

namespace CoprimePair

def bottomClass (g : Sp n ℤ) : Classes n := Quotient.mk _ (bottom g)

/-- The matrix pairs from the single double coset P w Γ. -/
def cusp (Γ : Subgroup (Sp n ℤ)) (w : Sp n ℤ) : Set (Classes n) :=
  Set.range (fun γ : Γ => bottomClass (w * γ.val))

private theorem bottomClass_surjective : Function.Surjective (bottomClass (n := n)) := by
  intro x
  obtain ⟨c, rfl⟩ := cosetEquiv.surjective x
  exact ⟨c.out,rfl⟩

private theorem right_cancel (g h t : Sp n ℤ)
    (he : bottomClass (g*t) = bottomClass (h*t)) : bottomClass g = bottomClass h := by
  have he' := (coset_iff_basis (g*t) (h*t)).mpr (Quotient.exact he)
  rw [Quotient.eq,QuotientGroup.rightRel_apply,_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at he'
  apply Quotient.sound
  apply (coset_iff_basis g h).mp
  rwa [Quotient.eq, QuotientGroup.rightRel_apply]

/-- A single orbit controls the full series for every nonnegative function
that changes by at most a constant factor under each right translation. -/
theorem summable_from_cusp (Γ : Subgroup (Sp n ℤ)) [Γ.FiniteIndex] (w : Sp n ℤ)
    (f : Classes n → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hc : ∀ t : Sp n ℤ, ∃ c : ℝ, 0 < c ∧ ∀ g : Sp n ℤ,
      f (bottomClass (g*t)) ≤ c * f (bottomClass g))
    (hs : Summable (fun x : ↥(cusp Γ w) => f x.val)) : Summable f := by
  classical
  let Q := (Sp n ℤ) ⧸ Γ
  let : Fintype Q := Fintype.ofFinite _
  choose g hg using (bottomClass_surjective (n := n))
  let q (x : Classes n) : Q := Quotient.mk _ ((g x)⁻¹ * w)
  have hm (x : Classes n) : bottomClass (g x * (q x).out) ∈ cusp Γ w := by
    have ht : (((g x)⁻¹ * w)⁻¹ * (q x).out) ∈ Γ := by
      apply (QuotientGroup.leftRel_apply).mp
      exact Quotient.exact (Quotient.out_eq (q x)).symm
    refine ⟨⟨_,ht⟩,?_⟩
    change bottomClass (w * (((g x)⁻¹ * w)⁻¹ * (q x).out)) = _
    rw [_root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  let code (x : Classes n) : Q × ↥(cusp Γ w) :=
    (q x,⟨bottomClass (g x * (q x).out),hm x⟩)
  have hi : Function.Injective code := by
    intro x y h
    have eq : q x = q y := congrArg Prod.fst h
    have e : bottomClass (g x * (q x).out) = bottomClass (g y * (q y).out) :=
      congrArg Subtype.val (congrArg Prod.snd h)
    rw [eq] at e
    simpa only [hg] using right_cancel _ _ _ e
  choose c hp hb using hc
  have hq : Summable (fun i : Q => c (i.out)⁻¹) := (hasSum_fintype _).summable
  have hh := hq.mul_of_nonneg hs (fun i => (hp _).le) (fun x => hf _)
  refine (hh.comp_injective hi).of_nonneg_of_le hf (fun x => ?_)
  change f x ≤ c (q x).out⁻¹ * f (bottomClass (g x * (q x).out))
  have h := hb (q x).out⁻¹ (g x * (q x).out)
  rwa [mul_inv_cancel_right,hg] at h

end CoprimePair

/-- A compact family of positive metrics, compared to one fixed metric. -/
theorem compare_metrics {F : Set (Matrix (Choice n) (Choice n) ℝ)}
    (hc : IsCompact F) (hne : F.Nonempty) {K : Matrix (Choice n) (Choice n) ℝ}
    (hF : ∀ H ∈ F, H.PosDef) (hK : K.PosDef) (r : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ H ∈ F, ∀ v : Vec n, v ≠ 0 → height H v ^ r ≤ c * height K v ^ r := by
  let S := sphere (0 : Choice n → ℝ) 1
  let q (M : Matrix (Choice n) (Choice n) ℝ) (x : Choice n → ℝ) := x ⬝ᵥ M *ᵥ x
  have hpos {M : Matrix (Choice n) (Choice n) ℝ} (h : M.PosDef)
      (x) (hx : x ∈ S) : 0 < q M x := by
    have hx0 : x ≠ 0 := by intro e; simp [S,e] at hx
    simpa only [q,star_trivial] using h.dotProduct_mulVec_pos hx0
  have hcont (M) : Continuous (q M) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have normed (x : Choice n → ℝ) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ S := by
    unfold S
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have : Nonempty (Choice n) := ⟨Sum.inr⟩
  have hS : S.Nonempty := ⟨_,normed 1 one_ne_zero⟩
  have hQ : ContinuousOn (fun u => q u.1 u.2 / q K u.2) (F ×ˢ S) :=
    (continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)).continuousOn.div
      ((hcont K).comp continuous_snd).continuousOn (fun x hx => (hpos hK x.2 hx.2).ne')
  obtain ⟨⟨A,y⟩,⟨hA,hy⟩,hmax⟩ := (hc.prod (isCompact_sphere _ _)).exists_isMaxOn
    (hne.prod hS) (hQ.rpow_const (p := r) fun x hx =>
      .inl (div_pos (hpos (hF x.1 hx.1) _ hx.2) (hpos hK _ hx.2)).ne')
  refine ⟨_,Real.rpow_pos_of_pos (div_pos (hpos (hF A hA) y hy) (hpos hK y hy)) r,
    fun H hh v hv => ?_⟩
  have hH := hF H hh
  have hx : realVec v ≠ 0 := fun e => hv (realVec_injective (e.trans realVec_zero.symm))
  have hr (M) : q M (‖realVec v‖⁻¹ • realVec v) =
      (‖realVec v‖⁻¹ * ‖realVec v‖⁻¹) * height M v := by
    unfold q
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc]
    rfl
  have hm := hmax (show (H,‖realVec v‖⁻¹ • realVec v) ∈ F ×ˢ S from ⟨hh,normed _ hx⟩)
  have hm' : (q H (‖realVec v‖⁻¹ • realVec v) / q K (‖realVec v‖⁻¹ • realVec v)) ^ r
      ≤ (q A y / q K y)^r := hm
  have hne : ‖realVec v‖⁻¹ * ‖realVec v‖⁻¹ ≠ 0 := by
    have := norm_pos_iff.mpr hx
    positivity
  rw [hr,hr,mul_div_mul_left _ _ hne,Real.div_rpow (height_pos hH hv).le
    (height_pos hK hv).le,div_le_iff₀ (Real.rpow_pos_of_pos (height_pos hK hv) r)] at hm'
  exact hm'

namespace SiegelPoint
open CoprimePair
variable (z : SiegelPoint n)

private theorem denominator_height (g : Sp n ℤ) (a : ℝ) :
    z.matrixDenominator (bottomClass g) ^ a =
      height (metric z.lift) (plucker g) ^ (a/2) * (z.Y.det / n.factorial : ℝ) ^ (a/2) := by
  have hY : 0 < z.Y.det := z.pos.det_pos
  have h : (z.matrixDenominator (bottomClass g))^2 =
      height (metric z.lift) (plucker g) * (z.Y.det / n.factorial) := by
    change ‖(GlobalHecke.bot g.val z.Z).det‖ ^ 2 = _
    rw [← Complex.normSq_eq_norm_sq,← z.volSq_det,metric_height]
    change volSq g z.lift * z.Y.det =
      (n.factorial : ℝ) * volSq g z.lift * (z.Y.det / n.factorial)
    have hf : (0 : ℝ) < n.factorial := by positivity
    field_simp
  rw [← Real.mul_rpow (height_nonneg (metric_pos _) _) (by positivity), ← h,
    ← Real.rpow_natCast_mul (z.matrixDenominator_pos _).le]
  push_cast
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

private theorem denominator_compare (a : ℝ) (t : Sp n ℤ) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : Sp n ℤ,
      z.matrixDenominator (bottomClass (g*t)) ^ a ≤ c * z.matrixDenominator (bottomClass g) ^ a := by
  obtain ⟨c,hc,hb⟩ := compare_metrics (isCompact_singleton (x := metric (realSp t * z.lift)))
    (Set.singleton_nonempty _) (by rintro _ rfl; exact metric_pos _) (metric_pos z.lift) (a/2)
  refine ⟨c,hc,fun g => ?_⟩
  have he := metric_translate t z.lift ⟨plucker g,g,rfl⟩
  change _ = height _ (move t ⟨plucker g,g,rfl⟩).val at he
  rw [move_plucker] at he
  rw [denominator_height, denominator_height, ← mul_assoc c]
  have hY := z.pos.det_pos
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact he ▸ hb _ (Set.mem_singleton _) _ (plucker_ne_zero g)

/-- Each cusp of every finite-index subgroup has the full abscissa. -/
theorem sharp_cusp_absolute_iff (hn : 0 < n) (Γ : Subgroup (Sp n ℤ)) [Γ.FiniteIndex]
    (w : Sp n ℤ) (s : ℂ) :
    (Summable fun p : ↥(cusp Γ w) => z.matrixDenominator p.val ^ (-s.re)) ↔ (n:ℝ)+1 < s.re := by
  rw [← z.sharp_matrix_absolute_iff hn s]
  exact ⟨summable_from_cusp Γ w _ (fun p => Real.rpow_nonneg (z.matrixDenominator_pos p).le _)
    (z.denominator_compare (-s.re)),fun h => h.subtype _⟩

theorem sharp_cusp_iff (hn : 0 < n) (Γ : Subgroup (Sp n ℤ)) [Γ.FiniteIndex]
    (w : Sp n ℤ) (s : ℂ) :
    (Summable fun p : ↥(cusp Γ w) => z.matrixTerm s p.val) ↔ (n:ℝ)+1 < s.re := by
  rw [← summable_norm_iff]
  simp only [norm_matrixTerm,z.sharp_cusp_absolute_iff hn Γ w s]

end SiegelPoint
end RamifiedSiegelSeries.Spherical
