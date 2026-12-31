module

public import RamifiedSiegelSeries.GlobalSiegelClassical
public import RamifiedSiegelSeries.GlobalSiegelAction
public import RamifiedSiegelSeries.FlagIndependenceGerm

/-!
# Arbitrary integral representatives of the Hecke double coset

The pointwise automorphy needed to change representatives is applied on
the half-plane of convergence. The resulting finite sum is then compared
as a meromorphic germ. This avoids interchanging infinitely many germ
conditions with a quantifier over the congruence subgroup.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical.SiegelPoint
open Matrix Local Filter Topology
variable {p n : ℕ} [Fact p.Prime] {ω : ℚ_[p] → ℂ}

def Matches (p : ℕ) [Fact p.Prime] (ω : ℚ_[p] → ℂ) (ψ : ZMod p →* ℂ) :=
  ∀ d : ℤ, (d:ZMod p) ≠ 0 → ω (d:ℚ_[p]) = ψ d ∧ ψ d * ψ d = 1

theorem matches_one (p : ℕ) [Fact p.Prime] : Matches p 1 1 := by
  intro d _
  simp

theorem matches_quadratic (hω : TameQuadratic (p:ℤ_[p]) ω) :
    Matches p ω (Elliptic.legendreChar p).toMonoidHom := by
  intro d hd
  have hu : IsUnit (d:ℤ_[p]) := by
    rw [← IsLocalRing.notMem_maximalIdeal,← PadicInt.ker_toZMod,RingHom.mem_ker]
    simpa
  have he : ω (d:ℚ_[p]) = Elliptic.legendre p d := by
    simpa [Hasse.legendre,Elliptic.legendre] using (Hasse.legendre_eq hω hu).symm
  refine ⟨he,?_⟩
  change Elliptic.legendre p d * Elliptic.legendre p d = 1
  rw [← he,← sq]
  simpa using hω.2.2.1 (d:ℤ_[p]) hu

theorem level_automorphic {ψ : ZMod p →* ℂ} (hω : PrimeCharacter p ω)
    (hψ : Matches p ω ψ) (i : Fin (n+1)) (z : SiegelPoint n) (s : ℂ) :
    GlobalHecke.AutomorphicAt ψ 0 (onDomain (fun g => levelSeries p ω i g s)) z.Z := by
  intro h hh
  let γ : Sp n ℤ := ⟨h,hh.1⟩
  have hd : (h.toBlocks₂₂.det : ZMod p) ≠ 0 := by
    have h' := hh
    rw [← fromBlocks_toBlocks h] at h'
    have he := congrArg Matrix.det h'.left_inverse
    rw [det_mul,← RingHom.map_det,← RingHom.map_det,det_transpose,det_one] at he
    exact left_ne_zero_of_mul (ne_of_eq_of_ne he one_ne_zero : GlobalHecke.red p h.toBlocks₂₂.det *
      GlobalHecke.red p h.toBlocks₁₁.det ≠ 0)
  obtain ⟨he,hq⟩ := hψ _ hd
  have hl := cusp_left PadicInt.irreducible_p hω.unitParameter hω.tame hω.square i
    z.lift rfl (γ := γ) hh s
  change ω (h.toBlocks₂₂.det:ℚ_[p]) * _ = _ at hl
  rw [he] at hl
  have e : GlobalHecke.action h z.Z = (z.act (realSp γ)).Z := (z.act_Z γ).symm
  obtain ⟨k,hk,hk'⟩ := z.act_lift (realSp γ)
  rw [e,neg_zero,zpow_zero,one_mul,onDomain_Z,onDomain_Z,hk',
    levelSeries_cusp hω,levelSeries_cusp hω,cusp_right _ _ _ hk,← hl,
    ← mul_assoc,show GlobalHecke.red p h.toBlocks₂₂.det = (h.toBlocks₂₂.det:ZMod p) from rfl,
    hq,one_mul]

theorem independent (hω : PrimeCharacter p ω) (he : ω (-1) = 1) {s : ℂ} (hs : s ∈ domain₂) :
    LinearIndependent ℂ (fun i : Fin 3 => fun w : SiegelPoint 2 => levelSeries p ω i w.lift s) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  apply Fintype.linearIndependent_iff.mp (CuspLimit.independent_two hω he hs)
  funext g
  obtain ⟨k,hk,he⟩ := project_factor g
  have h := congrFun ha (project g)
  rw [Finset.sum_apply] at h ⊢
  simpa only [Pi.smul_apply,Pi.zero_apply,he,levelSeries_cusp hω,cusp_right _ _ _ hk] using h

variable (r : GlobalHecke.Orbits p 2 → Block 2 ℤ) (hr : ∀ o, r o ∈ o.val)
    (ψ : ZMod p →* ℂ) (z : SiegelPoint 2)

def hecke (f : Sp 2 ℝ → ℂ) := GlobalHecke.operator r ψ 0 (onDomain f) z.Z

theorem hecke_meromorphic {F : Sp 2 ℝ → ℂ → ℂ} (hm : ∀ g, Meromorphic (F g)) :
    Meromorphic (fun s => hecke r ψ z (fun g => F g s)) := by
  unfold hecke GlobalHecke.operator GlobalHecke.summand GlobalHecke.slash
  exact (Meromorphic.const _).fun_mul (Meromorphic.fun_sum fun _ _ =>
    (Meromorphic.const _).fun_mul ((Meromorphic.const _).fun_mul (onDomain_meromorphic hm _)))

include hr in
theorem hecke_eq (hω : PrimeCharacter p ω) (hψ : Matches p ω ψ)
    (i : Fin 3) (s : ℂ) :
    hecke r ψ z (fun g => levelSeries p ω i g s) =
      classicalUp p (fun g => levelSeries p ω i g s) z.lift := by
  rw [hecke,GlobalHecke.operator_average r hr,average_eq]
  intro S
  rw [← shift_Z]
  exact level_automorphic hω hψ _ _ _

include hr in
theorem hecke_germ (hω : PrimeCharacter p ω) (hψ : Matches p ω ψ)
    {F : Sp 2 ℝ → ℂ → ℂ} (hm : ∀ g, Meromorphic (F g))
    (i : Fin 3) (hi : ∀ g, ∀ t ∈ domain₂, F g t = levelSeries p ω i g t) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, hecke r ψ z (fun g => F g t) = classicalUp p (fun g => F g t) z.lift := by
  have hav : Meromorphic (fun t => classicalUp p (fun g => F g t) z.lift) :=
    (Meromorphic.fun_sum fun _ _ => hm _).fun_div (Meromorphic.const _)
  refine degree_two_unique (hecke_meromorphic r ψ z hm) hav ?_ s
  intro t ht
  rw [show (fun g => F g t) = (fun g => levelSeries p ω i g t) from funext (fun g => hi g t ht)]
  exact hecke_eq r hr ψ z hω hψ i t

end RamifiedSiegelSeries.Spherical.SiegelPoint
