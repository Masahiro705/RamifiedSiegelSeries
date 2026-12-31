module

public import RamifiedSiegelSeries.GlobalPoisson

/-!
# Completed nonholomorphic Eisenstein series in degree one

The sum is over all nonzero integer pairs. This normalization includes
the factor 2 ζ(2s) from the nonprimitive pairs and the two orientations.
The regularized Mellin transform gives a continuation with explicit
principal parts. Its agreement with the convergent sum is a theorem.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic
open Real Complex MeasureTheory Set Filter
open scoped UpperHalfPlane Topology
variable (z : ℍ)

def thetaPair : WeakFEPair ℂ where
  f := theta z
  g := theta z
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (theta_continuous z).locallyIntegrableOn measurableSet_Ioi
  hg_int := (theta_continuous z).locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq x hx := by simpa using theta_inversion z (show 0 < x from hx)
  hf_top := theta_decay z
  hg_top := theta_decay z

def completed (s : ℂ) : ℂ := (thetaPair z).Λ s

theorem completed_eq (s : ℂ) : completed z s =
    (thetaPair z).Λ₀ s - 1/s - 1/(1-s) := by
  simp [completed,WeakFEPair.Λ,thetaPair]

theorem completed_entire : Differentiable ℂ (thetaPair z).Λ₀ :=
  (thetaPair z).differentiable_Λ₀

theorem completed_meromorphic : Meromorphic (completed z) := by
  intro t
  have h1 := MeromorphicAt.const (1:ℂ) t
  have hi := MeromorphicAt.id t
  simp_rw [show completed z = fun s => (thetaPair z).Λ₀ s - 1/s - 1/(1-s) from
    funext (completed_eq z)]
  exact (((completed_entire z).analyticAt t).meromorphicAt.sub (h1.div hi)).sub
    (h1.div (h1.sub hi))

theorem completed_reflection (s : ℂ) : completed z (1-s) = completed z s := by
  have he : (thetaPair z).symm = thetaPair z := by
    unfold thetaPair WeakFEPair.symm
    congr 1
    simp
  have hh := (thetaPair z).functional_equation s
  rw [he] at hh
  simpa [completed,thetaPair] using hh

theorem residue_one : Tendsto (fun s : ℂ => (s-1)*completed z s) (𝓝[≠] 1) (𝓝 1) := by
  simpa [thetaPair,completed] using (thetaPair z).Λ_residue_k

theorem residue_zero : Tendsto (fun s : ℂ => s*completed z s) (𝓝[≠] 0) (𝓝 (-1)) := by
  simpa [thetaPair,completed] using (thetaPair z).Λ_residue_zero

def term (s : ℂ) (v : Coord) : ℂ :=
  (π:ℂ)^(-s) * Gamma s / (height z v : ℂ)^s

theorem completed_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (term z s) (completed z s) := by
  have h := hasSum_mellin_pi_mul₀ (a := fun _ => 1) (height_nonneg z)
    (show 0 < s.re by linarith) (F := fun t => theta z t - 1)
    (fun t ht => by simpa [gauss] using theta_sub z (show 0 < t from ht))
    (by simpa using summable_height z hs)
  have hm : mellin (fun t => theta z t - 1) s = completed z s :=
    ((thetaPair z).hasMellin hs).2
  unfold term
  simpa only [mul_one,hm] using h

end RamifiedSiegelSeries.Elliptic
