module

public import RamifiedSiegelSeries.GunjiCount

/-!
# Multiplicativity of representation numbers over finite products

The bijections work on maps satisfying the quadratic identity, before any
normalizing powers are introduced. Their inverses assemble the coordinates
of the local maps. No choice of additive characters is needed.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Local
open Matrix Finset
open scoped Classical

variable {n a : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- Representations of the given quadratic function. -/
abbrev GunjiRep (π : R) (C : Matrix (Fin n) (Fin n) R) (a : ℕ) :=
  {f : GunjiMap R n a // gunjiPullback π f = quad C}

namespace GunjiRep

theorem map_quad (ρ : R →+* S) (C : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    ρ (quad C v) = quad (C.map ρ) (ρ ∘ v) := by
  simp [quad,mulVec,dotProduct,map_sum]

theorem map_pullback (ρ : R →+* S) (π : R) (f : GunjiMap R n a) (v : Fin n → R) :
    ρ (gunjiPullback π f v) = gunjiPullback (ρ π) (fun i => ρ ∘ f i) (ρ ∘ v) := by
  have he (i : GunjiIndex a) : ρ (gunjiLine π i) = gunjiLine (ρ π) i := by
    unfold gunjiLine
    split_ifs <;> simp
  simp [gunjiPullback,map_sum,he,dotProduct]

variable {π : R} {C : Matrix (Fin n) (Fin n) R}

def map (ρ : R →+* S) (hρ : Function.Surjective ρ) (f : GunjiRep π C a) :
    GunjiRep (ρ π) (C.map ρ) a := by
  refine ⟨fun i => ρ ∘ f.val i,?_⟩
  funext v
  have he : v = ρ ∘ (Function.surjInv hρ ∘ v) :=
    funext fun i => (Function.surjInv_eq hρ (v i)).symm
  rw [he,← map_pullback,← map_quad,f.property]

def equiv (e : R ≃+* S) (π : R) (C : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    GunjiRep π C a ≃ GunjiRep (e π) (C.map e) a where
  toFun := map e.toRingHom e.surjective
  invFun f := ⟨fun i j => e.symm (f.val i j),by
    funext v
    apply e.injective
    change e.toRingHom (gunjiPullback π (fun i j => e.symm (f.val i j)) v) = e.toRingHom (quad C v)
    rw [map_quad,map_pullback]
    simpa only [Function.comp_def,RingEquiv.coe_toRingHom,RingEquiv.apply_symm_apply]
      using congrFun f.property (e ∘ v)⟩
  left_inv f := Subtype.ext (funext fun _ => funext fun _ => e.symm_apply_apply _)
  right_inv f := Subtype.ext (funext fun _ => funext fun _ => e.apply_symm_apply _)

def prodEquiv (π : R × S) (C : Matrix (Fin n) (Fin n) (R × S)) (a : ℕ) :
    GunjiRep π C a ≃ GunjiRep π.1 (C.map Prod.fst) a × GunjiRep π.2 (C.map Prod.snd) a where
  toFun f := (map (RingHom.fst R S) (fun x => ⟨(x,0),rfl⟩) f,
    map (RingHom.snd R S) (fun x => ⟨(0,x),rfl⟩) f)
  invFun f := ⟨fun i j => (f.1.val i j,f.2.val i j),by
    funext v
    apply Prod.ext
    · change RingHom.fst R S _ = RingHom.fst R S _
      rw [map_quad,map_pullback]
      exact congrFun f.1.property _
    · change RingHom.snd R S _ = RingHom.snd R S _
      rw [map_quad,map_pullback]
      exact congrFun f.2.property _⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {ι : Type*} {T : ι → Type*} [∀ i, CommRing (T i)]

def piEquiv (π : ∀ i, T i) (C : Matrix (Fin n) (Fin n) (∀ i, T i)) (a : ℕ) :
    GunjiRep π C a ≃ (∀ i, GunjiRep (π i) (C.map (fun y => y i)) a) where
  toFun f i := map (Pi.evalRingHom T i)
    (fun x => ⟨Function.update 0 i x,Function.update_self ..⟩) f
  invFun f := ⟨fun k j i => (f i).val k j,by
    funext v i
    change Pi.evalRingHom T i (gunjiPullback π (fun k j i => (f i).val k j) v) =
      Pi.evalRingHom T i (quad C v)
    rw [map_quad,map_pullback]
    exact congrFun (f i).property _⟩
  left_inv _ := rfl
  right_inv _ := rfl

end GunjiRep

section
variable [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

theorem gunjiCount_equiv (e : R ≃+* S) (π : R) (C : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    gunjiCount π C a = gunjiCount (e π) (C.map e) a :=
  Fintype.card_congr (GunjiRep.equiv e π C a)

theorem gunjiDensity_equiv (e : R ≃+* S) (π : R) (C : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    gunjiDensity π C a = gunjiDensity (e π) (C.map e) a := by
  rw [gunjiDensity,gunjiDensity,gunjiCount_equiv e,Fintype.card_congr e.toEquiv]

theorem gunjiCount_prod (π : R × S) (C : Matrix (Fin n) (Fin n) (R × S)) (a : ℕ) :
    gunjiCount π C a =
      gunjiCount π.1 (C.map Prod.fst) a * gunjiCount π.2 (C.map Prod.snd) a :=
  (Fintype.card_congr (GunjiRep.prodEquiv π C a)).trans (Fintype.card_prod _ _)

theorem gunjiDensity_prod (π : R × S) (C : Matrix (Fin n) (Fin n) (R × S)) (a : ℕ) :
    gunjiDensity π C a =
      gunjiDensity π.1 (C.map Prod.fst) a * gunjiDensity π.2 (C.map Prod.snd) a := by
  rw [gunjiDensity,gunjiDensity,gunjiDensity,gunjiCount_prod,Fintype.card_prod,
    Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow,div_mul_div_comm,mul_mul_mul_comm]

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
    [∀ i, CommRing (T i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]

theorem gunjiCount_pi (π : ∀ i, T i) (C : Matrix (Fin n) (Fin n) (∀ i, T i)) (a : ℕ) :
    gunjiCount π C a = ∏ i, gunjiCount (π i) (C.map (fun y => y i)) a :=
  (Fintype.card_congr (GunjiRep.piEquiv π C a)).trans Fintype.card_pi

theorem gunjiDensity_pi (π : ∀ i, T i) (C : Matrix (Fin n) (Fin n) (∀ i, T i)) (a : ℕ) :
    gunjiDensity π C a = ∏ i, gunjiDensity (π i) (C.map (fun y => y i)) a := by
  simp only [gunjiDensity,gunjiCount_pi,Fintype.card_pi,Nat.cast_prod,prod_div_distrib,
    prod_mul_distrib,prod_pow]

end RamifiedSiegelSeries.Local
