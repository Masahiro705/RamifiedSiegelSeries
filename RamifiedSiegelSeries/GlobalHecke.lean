module

public import RamifiedSiegelSeries.HeckeCoset
public import RamifiedSiegelSeries.CardSym
public import Mathlib.Data.ZMod.Basic

/-!
# The integral level-p double coset

Classical convention of Gunji, arXiv:2306.10696, §2.1. The diagonal
similitude is diag(1,p), and the cosets are Γ₀(p)γ. All factorizations
take place over the integers. The congruence argument even allows
composite positive levels.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Matrix Local

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev red (p : ℕ) := Int.castRingHom (ZMod p)

variable {n p : ℕ} {k l : Block n ℤ} {A B C D : Mat n}

/-- The congruence subgroup as a predicate on integral block matrices. -/
def Gamma (p : ℕ) (k : Block n ℤ) : Prop :=
  k ∈ symplecticGroup (Fin n) ℤ ∧ (red p).mapMatrix k.toBlocks₂₁ = 0

theorem Gamma.one (p n : ℕ) : Gamma p (1 : Block n ℤ) := by
  refine ⟨one_mem _,?_⟩
  rw [← fromBlocks_one, toBlocks_fromBlocks₂₁, map_zero]

theorem Gamma.mul (hk : Gamma p k) (hl : Gamma p l) : Gamma p (k*l) := by
  refine ⟨mul_mem hk.1 hl.1,?_⟩
  rw [← fromBlocks_toBlocks k, ← fromBlocks_toBlocks l, fromBlocks_multiply,
    toBlocks_fromBlocks₂₁, map_add, map_mul, map_mul, hk.2, hl.2, Matrix.zero_mul,
    Matrix.mul_zero, add_zero]

theorem Gamma.inv (hk : Gamma p k) :
    Gamma p (↑((⟨k,hk.1⟩ : symplecticGroup (Fin n) ℤ)⁻¹) : Block n ℤ) := by
  refine ⟨Subtype.property _,?_⟩
  rw [SymplecticGroup.coe_inv]
  change (red p).mapMatrix ((-J _ ℤ * kᵀ * J _ ℤ).toBlocks₂₁) = 0
  rw [← fromBlocks_toBlocks k,fromBlocks_transpose]
  simp only [J,Matrix.neg_mul,fromBlocks_multiply,Matrix.zero_mul,Matrix.one_mul,
    Matrix.mul_zero,Matrix.mul_one,Matrix.neg_mul,Matrix.mul_neg,add_zero,zero_add,
    neg_neg]
  change (red p).mapMatrix (-k.toBlocks₂₁ᵀ) = 0
  rw [map_neg,show (red p).mapMatrix k.toBlocks₂₁ᵀ = ((red p).mapMatrix k.toBlocks₂₁)ᵀ from rfl,
    hk.2,transpose_zero,neg_zero]

/-- The same condition packaged as a subgroup of Sp(2n,ℤ). -/
def gammaSubgroup (p n : ℕ) : Subgroup (symplecticGroup (Fin n) ℤ) where
  carrier := {g | Gamma p g.val}
  one_mem' := Gamma.one p n
  mul_mem' := fun ha hb => Gamma.mul ha hb
  inv_mem' := fun ha => Gamma.inv ha

def upperZ (S : Sym n ℤ) : Block n ℤ := fromBlocks 1 S.val 0 1

theorem Gamma.upper (p : ℕ) (S : Sym n ℤ) : Gamma p (upperZ S) := by
  exact ⟨upper_symplectic S, by rw [upperZ,toBlocks_fromBlocks₂₁,map_zero]⟩

theorem Gamma.left_inverse (hk : Gamma p (fromBlocks A B C D)) :
    (red p).mapMatrix Dᵀ * (red p).mapMatrix A = 1 := by
  have hc := hk.2
  rw [toBlocks_fromBlocks₂₁] at hc
  have he := congrArg Matrix.transpose (SymplecticGroup.fromBlocks_mem_iff.mp hk.1).2.2
  simp only [transpose_sub,transpose_mul,transpose_transpose,transpose_one] at he
  simpa only [map_sub,map_mul,hc,Matrix.mul_zero,sub_zero,map_one] using
    congrArg (red p).mapMatrix he

/-- The unique upper symmetric residue digit of a level matrix. -/
theorem Gamma.digit (hk : Gamma p (fromBlocks A B C D)) :
    ∃ S : Sym n (ZMod p), (red p).mapMatrix B = (red p).mapMatrix A * S.val := by
  have he : (Dᵀ * B).IsSymm := by
    rw [IsSymm,transpose_mul,transpose_transpose]
    exact (SymplecticGroup.fromBlocks_mem_iff.mp hk.1).2.1
  refine ⟨⟨(red p).mapMatrix (Dᵀ * B), he.map _⟩,?_⟩
  change _ = _ * (red p).mapMatrix (Dᵀ * B)
  rw [map_mul, ← Matrix.mul_assoc,mul_eq_one_comm.mp hk.left_inverse, Matrix.one_mul]

def tau (p n : ℕ) : Block n ℤ := fromBlocks 1 0 0 ((p:ℤ) • 1)

def liftSym (S : Sym n (ZMod p)) : Sym n ℤ :=
  ⟨S.val.map (fun x => (x.val:ℤ)), S.property.map _⟩

def representative (S : Sym n (ZMod p)) : Block n ℤ :=
  fromBlocks 1 (liftSym S).val 0 ((p:ℤ) • 1)

theorem representative_eq (S : Sym n (ZMod p)) :
    representative S = tau p n * upperZ (liftSym S) := by
  simp [representative,tau,upperZ,fromBlocks_multiply]

@[simp] theorem red_multiple (p : ℕ) (A : Mat n) :
    (red p).mapMatrix ((p:ℤ) • A) = 0 := by
  refine Matrix.ext fun i j => ?_
  change ((↑((p:ℤ)*A i j)) : ZMod p) = 0
  rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]

variable [NeZero p]

@[simp] theorem red_lift (S : Sym n (ZMod p)) : (red p).mapMatrix (liftSym S).val = S.val := by
  refine Matrix.ext fun i j => ?_
  exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (S.val i j))

omit [NeZero p] in
theorem divide_block (h : (red p).mapMatrix B = 0) : ∃ V : Mat n, B = (p:ℤ) • V := by
  have hd (i j : Fin n) : (p:ℤ) ∣ B i j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (congrArg (fun M => M i j) h)
  choose W hW using hd
  exact ⟨Matrix.of W, Matrix.ext hW⟩

theorem conjugate (hk : fromBlocks A ((p:ℤ) • B) C D ∈ symplecticGroup (Fin n) ℤ) :
    Gamma p (fromBlocks A B ((p:ℤ) • C) D) := by
  have hp : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne _)
  refine ⟨?_,red_multiple _ _⟩
  simp only [SymplecticGroup.fromBlocks_mem_iff,transpose_smul,Matrix.mul_smul,Matrix.smul_mul] at hk ⊢
  exact ⟨congrArg ((p:ℤ) • ·) hk.1,(smul_right_inj hp).mp hk.2.1,hk.2.2⟩

theorem push_tau (hk : k ∈ symplecticGroup (Fin n) ℤ)
    (hb : (red p).mapMatrix k.toBlocks₁₂ = 0) :
    ∃ l, Gamma p l ∧ tau p n * k = l * tau p n := by
  obtain ⟨E,hE⟩ := divide_block hb
  rw [← fromBlocks_toBlocks k,hE] at hk ⊢
  refine ⟨_,conjugate hk,?_⟩
  simp only [tau,fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,smul_zero,add_zero,zero_add]

theorem tau_factor (hk : Gamma p k) : ∃ (S : Sym n (ZMod p)) (l : Block n ℤ),
    Gamma p l ∧ tau p n * k = l * representative S := by
  have hk' := hk
  rw [← fromBlocks_toBlocks k] at hk'
  obtain ⟨S,hS⟩ := hk'.digit
  let N : Sym n ℤ := ⟨-(liftSym S).val,(liftSym S).property.neg⟩
  have hb : (red p).mapMatrix (k * upperZ N).toBlocks₁₂ = 0 := by
    rw [← fromBlocks_toBlocks k,upperZ,fromBlocks_multiply,toBlocks_fromBlocks₁₂,Matrix.mul_one,
      map_add,map_mul,hS]
    rw [show N.val = -(liftSym S).val from rfl,map_neg,red_lift,Matrix.mul_neg,neg_add_cancel]
  obtain ⟨l,hl,he⟩ := push_tau (mul_mem hk.1 (upper_symplectic N)) hb
  change tau p n * (k * upperZ N) = _ at he
  have hc : upperZ N * upperZ (liftSym S) = 1 := by
    simp [N,upperZ,fromBlocks_multiply]
  refine ⟨S,l,hl,?_⟩
  rw [representative_eq, ← Matrix.mul_assoc,← he, Matrix.mul_assoc, Matrix.mul_assoc k,
    hc,Matrix.mul_one]

/-- Membership in an integral coset Γ₀(p)γ. -/
def leftOrbit (p : ℕ) (γ : Block n ℤ) : Set (Block n ℤ) :=
  {g | ∃ k, Gamma p k ∧ g = k * γ}

def doubleCoset (p n : ℕ) : Set (Block n ℤ) :=
  {g | ∃ k l, Gamma p k ∧ Gamma p l ∧ g = k * tau p n * l}

theorem doubleCoset_eq (p n : ℕ) [NeZero p] :
    doubleCoset p n = ⋃ S : Sym n (ZMod p), leftOrbit p (representative S) := by
  ext g
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨k,l,hk,hl,rfl⟩
    obtain ⟨S,m,hm,he⟩ := tau_factor hl
    exact ⟨S,k*m,hk.mul hm,by rw [Matrix.mul_assoc,he,Matrix.mul_assoc]⟩
  · rintro ⟨S,k,hk,rfl⟩
    exact ⟨k,_,hk,Gamma.upper p (liftSym S),by rw [representative_eq,Matrix.mul_assoc]⟩

theorem orbit_unique {S T : Sym n (ZMod p)} (hk : Gamma p k)
    (he : k * representative S = l * representative T) : S = T := by
  rw [← fromBlocks_toBlocks k] at hk he
  rw [← fromBlocks_toBlocks l] at he
  rw [representative,representative,fromBlocks_multiply,fromBlocks_multiply,
    fromBlocks_inj] at he
  have h1 := he.1
  simp only [Matrix.mul_one,Matrix.mul_zero,add_zero] at h1
  have h2 := congrArg (red p).mapMatrix he.2.1
  simp only [Matrix.mul_smul, Matrix.mul_one,map_add,map_mul,red_lift,red_multiple,add_zero,
    ← h1] at h2
  have h3 := congrArg ((red p).mapMatrix k.toBlocks₂₂ᵀ * ·) h2
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hk.left_inverse,Matrix.one_mul,Matrix.one_mul] at h3
  exact Subtype.ext h3

theorem orbits_disjoint (p n : ℕ) [NeZero p] :
    Pairwise (fun S T : Sym n (ZMod p) =>
      Disjoint (leftOrbit p (representative S)) (leftOrbit p (representative T))) := by
  intro S T hST
  refine Set.disjoint_left.mpr ?_
  rintro g ⟨k,hk,hk'⟩ ⟨l,_,hl'⟩
  exact hST (orbit_unique hk (hk'.symm.trans hl'))

theorem unique_digit {g : Block n ℤ} (hg : g ∈ doubleCoset p n) :
    ∃! S : Sym n (ZMod p), g ∈ leftOrbit p (representative S) := by
  rw [doubleCoset_eq,Set.mem_iUnion] at hg
  obtain ⟨S,hS⟩ := hg
  refine ⟨S,hS,fun T hT => ?_⟩
  obtain ⟨k,_,hk'⟩ := hS
  obtain ⟨l,hl,hl'⟩ := hT
  exact orbit_unique hl (hl'.symm.trans hk')

end RamifiedSiegelSeries.GlobalHecke
