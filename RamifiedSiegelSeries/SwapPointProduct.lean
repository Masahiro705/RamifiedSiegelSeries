module

public import RamifiedSiegelSeries.SwapPoint

/-!
# The tail and point factors under an adjacent swap

Conjugating an involution transports all the point factors as long as
the two adjacent positions are not paired together. When both positions
are fixed at depth e+1, pairing them replaces two unit anchors by the
factor of a single transposition.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.Insertion.Swap.Window
open Finset

variable {n : ℕ} (w : Window n) (p : Params) {t : ℕ} {c : Config n}

def points (c : Config n) (t : ℕ) : ℂ :=
  tailWeight p c t * ∏ i, (p.pi * p.T * p.q) ^ c.x t i * w.basePoint p c t i

private theorem tailWeight_conj (c : Config n) (t : ℕ) :
    tailWeight p (w.conj c) t = tailWeight p c t := by
  unfold tailWeight
  congr 1
  apply prod_congr rfl
  intro l _
  have he : (∃ i, (w.conj c).b i = l) ↔ ∃ i, c.b i = l := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨w.τ i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨w.τ i,by simpa⟩
  have hm : (∑ i, if (w.conj c).b i ≤ l then 1 else (0 : ℕ)) =
      ∑ i, if c.b i ≤ l then 1 else 0 :=
    Equiv.sum_comp w.τ (fun i => if c.b i ≤ l then 1 else 0)
  simp only [tailFactor,he,hm]

private theorem basePoint_conj (h : Admissible w.H t c) (hn : c.s w.a ≠ w.b) (i : Fin n) :
    w.basePoint p (w.conj c) t (w.τ i) = w.basePoint p c t i := by
  by_cases hs : c.s i = i
  · rcases w.tri i with rfl|rfl|ho
    · simp only [basePoint,cs,cx,hs]
      simp [out]
    · simp only [basePoint,cs,cx,hs]
      simp [out]
    · simp only [basePoint,point,cs,cx,hs]
      rw [w.τo ho]
  have he : w.τ i < w.τ (c.s i) ↔ i < c.s i := by
    rcases w.tri i with rfl|rfl|ho
    · exact w.ltτ _ ⟨hs,hn⟩
    · exact w.ltτ _ ⟨fun hba => hn (hba ▸ h.invol w.b),hs⟩
    · exact w.τlt ho _
  simp only [basePoint,point,cs,cx,w.τ.injective.eq_iff,hs,he,false_and,ite_false]

theorem points_conj (h : Admissible w.H t c) (hn : c.s w.a ≠ w.b) :
    w.points p (w.conj c) t = w.points p c t := by
  rw [points,points,w.tailWeight_conj,← Equiv.prod_comp w.τ
    (fun i => (p.pi * p.T * p.q) ^ (w.conj c).x t i * w.basePoint p (w.conj c) t i)]
  simp_rw [w.cx,w.basePoint_conj p h hn]

theorem points_flip (h : Admissible w.H t c) (hs : w.special c t) (ha : c.s w.a = w.a) :
    w.points p (w.flip c) t = (1 - p.q⁻¹) * p.q⁻¹ * p.g ^ 2 * w.points p c t := by
  have hb : c.s w.b = w.b := by
    rcases hs.2.2 with ⟨_,hb⟩|⟨_,hba⟩
    · exact hb
    · exact (w.ne (h.invol.injective (ha.trans hba.symm))).elim
  have he : (∏ i ∈ w.extSet, w.basePoint p (w.flip c) t i) =
      ∏ i ∈ w.extSet, w.basePoint p c t i := by
    apply prod_congr rfl
    intro i hi
    unfold basePoint point
    rw [w.fo c (w.ext_mem.mp hi),fx]
  have hp : (∏ i, w.basePoint p (w.flip c) t i) =
      (1 - p.q⁻¹) * p.q⁻¹ * p.g ^ 2 * ∏ i, w.basePoint p c t i := by
    rw [w.prod2,w.prod2 (w.basePoint p c t),he]
    have ea : w.basePoint p c t w.a = 1 := by simp [basePoint,ha,out,anchor,hs.1]
    have eb : w.basePoint p c t w.b = 1 := by simp [basePoint,hb,out,anchor,hs.2.1]
    have ga : w.basePoint p (w.flip c) t w.a = (1 - p.q⁻¹) * p.q⁻¹ * p.g := by
      simp [basePoint,point,ha,hs.1,w.ne.symm,w.lt]
    have gb : w.basePoint p (w.flip c) t w.b = p.g := by
      simp [basePoint,point,hb,hs.2.1,w.ne,w.lt.not_gt]
    rw [ga,gb,ea,eb]
    ring
  have htail : tailWeight p (w.flip c) t = tailWeight p c t := rfl
  simp only [points,prod_mul_distrib,hp,htail,fx]
  ring

end RamifiedSiegelSeries.Insertion.Swap.Window
