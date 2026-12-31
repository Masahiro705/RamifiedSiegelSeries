module

public import RamifiedSiegelSeries.GlobalPluckerMinor
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# The integral quotient and the two orientations

For positive genus, reversal of one coordinate changes the orientation
of the Plücker tuple. Thus each coset of the integral Siegel parabolic
occurs twice in the oriented image. For an absolutely convergent even
summand the oriented sum is twice the parabolic quotient sum.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Spherical
open Matrix

variable {n : ℕ}

def siegelParabolic (n : ℕ) : Subgroup (symplecticGroup (Fin n) ℤ) where
  carrier := {g | g.val.toBlocks₂₁ = 0}
  one_mem' := by
    change (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ).toBlocks₂₁ = 0
    rw [← fromBlocks_one,toBlocks_fromBlocks₂₁]
  mul_mem' := by
    intro a b ha hb
    change a.val.toBlocks₂₁ = 0 at ha
    change b.val.toBlocks₂₁ = 0 at hb
    change (a.val * b.val).toBlocks₂₁ = 0
    rw [← fromBlocks_toBlocks a.val,← fromBlocks_toBlocks b.val,fromBlocks_multiply,
      toBlocks_fromBlocks₂₁,ha,hb,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  inv_mem' := by
    intro a ha
    change a.val.toBlocks₂₁ = 0 at ha
    change (↑a⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ).toBlocks₂₁ = 0
    rw [SymplecticGroup.coe_inv,← fromBlocks_toBlocks a.val,ha,fromBlocks_transpose]
    simp [J,fromBlocks_neg,fromBlocks_multiply]

abbrev Coset (n : ℕ) := Quotient (QuotientGroup.rightRel (siegelParabolic n))

theorem coset_iff (g h : symplecticGroup (Fin n) ℤ) :
    (Quotient.mk _ g : Coset n) = Quotient.mk _ h ↔
      (plucker h = plucker g ∨ plucker h = -plucker g) := by
  rw [Quotient.eq,QuotientGroup.rightRel_apply,plucker_eq_or_neg_iff]
  rfl

theorem orientation_reversal (hn : 0 < n) :
    ∃ g : symplecticGroup (Fin n) ℤ, g.val.toBlocks₂₁ = 0 ∧ g.val.toBlocks₂₂.det = -1 := by
  let i : Fin n := ⟨0,hn⟩
  let D := diagonal (fun k : Fin n => if k = i then (-1 : ℤ) else 1)
  have h : Dᵀ * D = 1 := by
    rw [show Dᵀ = D from diagonal_transpose _]
    unfold D
    rw [diagonal_mul_diagonal,← diagonal_one]
    refine congrArg diagonal (funext fun k => ?_)
    split <;> simp
  have hg : fromBlocks D 0 0 D ∈ symplecticGroup (Fin n) ℤ := by
    simp [SymplecticGroup.fromBlocks_mem_iff,h]
  refine ⟨⟨_,hg⟩,rfl,?_⟩
  change D.det = -1
  simp [D,det_diagonal]

theorem oriented_neg (hn : 0 < n) {v : Vec n} (hv : v ∈ oriented n) :
    -v ∈ oriented n := by
  obtain ⟨g,rfl⟩ := hv
  obtain ⟨w,hc,hd⟩ := orientation_reversal hn
  exact ⟨w*g,by rw [plucker_parabolic_mul _ _ hc,hd,neg_one_smul]⟩

theorem plucker_ne_neg (g : symplecticGroup (Fin n) ℤ) : plucker g ≠ -plucker g := by
  intro he
  apply plucker_ne_zero g
  funext i
  have h := congrFun he i
  simp only [Pi.neg_apply] at h
  change plucker g i = 0
  omega

def signedTuple (hn : 0 < n) (c : Coset n × Bool) : oriented n :=
  ⟨if c.2 then -plucker c.1.out else plucker c.1.out,by
    split
    · exact oriented_neg hn ⟨_,rfl⟩
    · exact ⟨_,rfl⟩⟩

theorem signedTuple_bijective (hn : 0 < n) : Function.Bijective (signedTuple hn) := by
  constructor
  · rintro ⟨c,a⟩ ⟨d,b⟩ h
    have he := congrArg Subtype.val h
    have hc : c = d := by
      have hcd : (Quotient.mk _ d.out : Coset n) = Quotient.mk _ c.out := by
        rw [coset_iff]
        cases a <;> cases b <;> simp [signedTuple] at he <;>
          first | exact Or.inl he | exact Or.inr he | exact Or.inr (neg_eq_iff_eq_neg.mp he)
      simpa using hcd.symm
    subst d
    cases a <;> cases b <;> simp [signedTuple,plucker_ne_neg,Ne.symm (plucker_ne_neg _)] at he ⊢
  · rintro ⟨v,g,rfl⟩
    let c : Coset n := Quotient.mk _ g
    have he := (coset_iff c.out g).mp (Quotient.out_eq c)
    rcases he with h|h
    · exact ⟨(c,false),Subtype.ext h.symm⟩
    · exact ⟨(c,true),Subtype.ext h.symm⟩

def signedCosetEquiv (hn : 0 < n) : (Coset n × Bool) ≃ oriented n :=
  Equiv.ofBijective _ (signedTuple_bijective hn)

theorem tsum_oriented (hn : 0 < n) (f : Vec n → ℂ) (he : ∀ v, f (-v) = f v)
    (hs : Summable (fun v : oriented n => f v.val)) :
    (∑' v : oriented n, f v.val) = 2 * ∑' c : Coset n, f (plucker c.out) := by
  let E := signedCosetEquiv hn
  have h : Summable (fun a => f (E a).val) := hs.comp_injective E.injective
  rw [← E.tsum_eq (fun v => f v.val),h.tsum_prod,← tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [tsum_fintype,Fintype.sum_bool]
  change f (-plucker c.out) + f (plucker c.out) = _
  rw [he,two_mul]

end RamifiedSiegelSeries.Spherical
