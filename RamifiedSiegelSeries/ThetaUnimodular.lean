module

public import RamifiedSiegelSeries.ThetaRational

/-! # Elliptic theta series for even unimodular rational lattices

The lattice sum is taken over the original subgroup, without choosing
a basis or code in its definition. Its Eisenstein identity in ranks
8 and 16 holds separately for each lattice.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Elliptic.EvenUnimodular
open Complex UpperHalfPlane Finset Filter
open scoped Manifold Topology Real Classical

variable {k : ℕ} (L : EvenUnimodular k)

def term (z : ℍ) (x : RationalSpace k) := exp (π*I*(rationalPair x x : ℂ)*(z:ℂ))

def theta (z : ℍ) := ∑' v : L.points, term z v.val

def scaleMap (v : Residue.Vectors L.code) : L.points :=
  ⟨L.scale v.val,(L.reduce_mem _).mp v.property⟩

theorem scaleMap_bijective : Function.Bijective L.scaleMap := by
  constructor
  · exact fun _ _ h => Subtype.ext (L.scale_inj (congrArg Subtype.val h))
  rintro ⟨x,hx⟩
  obtain ⟨v,rfl⟩ := L.scale_surj x hx
  exact ⟨⟨v,(L.reduce_mem _).mpr hx⟩,rfl⟩

theorem hasSum (z : ℍ) :
    HasSum (fun v : L.points => term z v.val) (Residue.codeTheta L.code z) := by
  rw [← (Equiv.ofBijective L.scaleMap L.scaleMap_bijective).hasSum_iff]
  refine (Residue.hasSum_codeTheta L.code z).congr_fun fun v => ?_
  change term z (L.scale v.val) = _
  rw [term,scale_pair,Residue.vectorTerm]
  push_cast
  congr 1
  simp only [sq]
  ring

theorem theta_eq : L.theta = Residue.codeTheta L.code :=
  funext fun z => (L.hasSum z).tsum_eq

theorem theta_T (z : ℍ) : L.theta (ModularGroup.T • z) = L.theta z := by
  rw [L.theta_eq,Residue.codeTheta_T]

theorem theta_S (hk : 4 ∣ k) (z : ℍ) :
    L.theta (ModularGroup.S • z) = (z:ℂ)^k * L.theta z := by
  rw [L.theta_eq,Residue.codeTheta_S L.code hk]

theorem theta_diff : MDiff L.theta := by
  rw [L.theta_eq]
  exact Residue.codeTheta_diff _

theorem theta_limit : Tendsto L.theta atImInfty (𝓝 1) := by
  rw [L.theta_eq]
  exact Residue.codeTheta_limit _

theorem theta_eq_E (hk : k = 4 ∨ k = 8) (z : ℍ) :
    L.theta z = ModularForm.E (by omega : 3 ≤ k) z := by
  rw [L.theta_eq,Residue.codeTheta_eq_E _ hk]

theorem hasSum_E (hk : k = 4 ∨ k = 8) (z : ℍ) :
    HasSum (fun v : L.points => term z v.val) (ModularForm.E (by omega : 3 ≤ k) z) :=
  Residue.codeTheta_eq_E L.code hk z ▸ L.hasSum z

theorem theta_same (L' : EvenUnimodular k) (hk : k = 4 ∨ k = 8) : L.theta = L'.theta :=
  funext fun z => (L.theta_eq_E hk z).trans (L'.theta_eq_E hk z).symm

theorem average_eq_E {ι : Type*} [Fintype ι] (D : ι → EvenUnimodular k)
    (w : ι → ℂ) (hw : ∑ i, w i ≠ 0) (hk : k = 4 ∨ k = 8) (z : ℍ) :
    genusTheta w (fun i => (D i).theta) z = ModularForm.E (by omega : 3 ≤ k) z :=
  genusTheta_eq_of_eq _ hw _ _ (fun i => (D i).theta_eq_E hk) z

end RamifiedSiegelSeries.Elliptic.EvenUnimodular
