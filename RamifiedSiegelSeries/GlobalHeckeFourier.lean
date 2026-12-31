module

public import RamifiedSiegelSeries.GlobalHeckeSlash
public import RamifiedSiegelSeries.HyperbolicPlane

/-!
# Fourier coefficients of the level-p Hecke operator

Coordinates are indexed by unordered pairs with repetitions. Thus a
frequency contains Tᵢᵢ and 2Tᵢⱼ for i<j, all integers, and its evaluation
on a symmetric argument is tr(TZ). The action on a convergent expansion
is obtained by translating individual digits and applying finite character
orthogonality. Both sides use HasSum, including for an infinite expansion.
-/

@[expose] public noncomputable section
namespace RamifiedSiegelSeries.GlobalHecke
open Matrix Local Finset

abbrev Frequency (n : ℕ) := Sym2 (Fin n) → ℤ

variable {n p : ℕ}

def entries (Z : Point n) : Sym2 (Fin n) → ℂ :=
  Sym2.lift ⟨fun i j => Z (min i j) (max i j),fun i j => by dsimp only; rw [min_comm i j,max_comm i j]⟩

def frequency (p : ℕ) (T : Frequency n) : Frequency n := fun i => p * T i

def exponent (T : Frequency n) (Z : Point n) : ℂ := ∑ i, (T i:ℂ) * entries Z i

def period : ℂ := 2 * Real.pi * Complex.I

def mode (T : Frequency n) (Z : Point n) : ℂ := Complex.exp (period * exponent T Z)

def residuePhase (p : ℕ) (a : ℤ) : ℂ := Complex.exp (period * a / p)

def dotDigit (T : Frequency n) (u : Sym2 (Fin n) → ZMod p) : ℤ :=
  ∑ i, T i * ((u i).val:ℤ)

theorem entries_shift (Z : Point n) (S : Sym n (ZMod p)) (i : Sym2 (Fin n)) :
    entries (shift Z S) i = (p:ℂ)⁻¹ * (entries Z i + ((symEntryEquiv n _ S i).val : ℂ)) := by
  induction i using Sym2.inductionOn with
  | mk j k =>
    have he : S.val (min j k) (max j k) = S.val j k := by
      rcases le_total j k with h|h
      · rw [min_eq_left h,max_eq_right h]
      rw [min_eq_right h,max_eq_left h,S.property.apply]
    change (p:ℂ)⁻¹ * (Z (min j k) (max j k) +
      (((S.val (min j k) (max j k)).val : ℤ) : ℂ)) =
        (p:ℂ)⁻¹ * (Z (min j k) (max j k) + ((S.val j k).val : ℂ))
    rw [he,Int.cast_natCast]

theorem mode_shift (T : Frequency n) (Z : Point n) (S : Sym n (ZMod p)) :
    mode T (shift Z S) = Complex.exp (period * exponent T Z / p) *
      residuePhase p (dotDigit T (symEntryEquiv n _ S)) := by
  rw [mode,residuePhase,← Complex.exp_add]
  congr 1
  simp only [exponent,entries_shift,dotDigit,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [NeZero p]

theorem frequency_injective (p n : ℕ) [NeZero p] :
    Function.Injective (frequency p : Frequency n → Frequency n) :=
  fun _ _ h => funext fun i =>
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne p)) (congrFun h i)

omit [NeZero p] in
theorem frequency_range (T : Frequency n) :
    T ∈ Set.range (frequency p) ↔ ∀ i, (T i : ZMod p) = 0 := by
  constructor
  · rintro ⟨U,rfl⟩ i
    rw [frequency,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  · intro h
    choose U hU using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h i)
    exact ⟨U,funext fun i => (hU i).symm⟩

theorem residuePhase_one (a : ℤ) : residuePhase p a = 1 ↔ (a : ZMod p) = 0 := by
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have h : period ≠ 0 := by simp [period]
  rw [residuePhase,Complex.exp_eq_one_iff,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d,Int.cast_injective (α := ℂ) ?_⟩
    rw [Int.cast_mul,Int.cast_natCast]
    apply mul_left_cancel₀ h
    rw [(div_eq_iff hp).mp hd]
    unfold period
    ring
  · rintro ⟨d,rfl⟩
    refine ⟨d,?_⟩
    rw [Int.cast_mul,Int.cast_natCast,div_eq_iff hp]
    unfold period
    ring

theorem residuePhase_congr {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    residuePhase p a = residuePhase p b := by
  have he := (residuePhase_one (p := p) (a-b)).mpr (by rw [Int.cast_sub,h,sub_self])
  rw [residuePhase,residuePhase,Complex.exp_eq_exp_iff_exp_sub_eq_one,← sub_div,← mul_sub,
    ← Int.cast_sub]
  exact he

theorem dotDigit_cast (T : Frequency n) (u : Sym2 (Fin n) → ZMod p) :
    (dotDigit T u : ZMod p) = ∑ i, (T i : ZMod p) * u i := by
  simp [dotDigit]

theorem vanish_digit (T : Frequency n) (hT : T ∉ Set.range (frequency p)) :
    ∑ S : Sym n (ZMod p), residuePhase p (dotDigit T (symEntryEquiv n _ S)) = 0 := by
  rw [frequency_range,not_forall] at hT
  obtain ⟨i,hi⟩ := hT
  let f := fun u : Sym2 (Fin n) → ZMod p => residuePhase p (dotDigit T u)
  have he := Equiv.sum_comp (symEntryEquiv n (ZMod p)) f
  let v : Sym2 (Fin n) → ZMod p := fun j => if i = j then 1 else 0
  refine he.trans (vanish_of_translation f (Equiv.addLeft v)
    ((residuePhase_one (p := p) (T i)).not.mpr hi) ?_)
  intro u
  change residuePhase p (dotDigit T (v + u)) = _ * residuePhase p (dotDigit T u)
  rw [residuePhase_congr (p := p) (a := dotDigit T (v+u)) (b := T i + dotDigit T u) (by
    rw [Int.cast_add,dotDigit_cast,dotDigit_cast]
    simp [v,mul_add,Finset.sum_add_distrib,mul_ite])]
  rw [residuePhase,residuePhase,residuePhase,Int.cast_add,mul_add,add_div,Complex.exp_add]

theorem mode_shift_frequency (T : Frequency n) (Z : Point n) (S : Sym n (ZMod p)) :
    mode (frequency p T) (shift Z S) = mode T Z := by
  have h : (dotDigit (frequency p T) (symEntryEquiv n _ S) : ZMod p) = 0 := by
    rw [dotDigit_cast]
    simp [frequency]
  have he : exponent (frequency p T) Z = (p:ℂ) * exponent T Z := by
    simp [frequency,exponent,Finset.mul_sum,mul_assoc]
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [mode_shift,(residuePhase_one _).mpr h,he,mul_one,mul_left_comm,mul_div_cancel_left₀ _ hp,mode]

theorem mode_vanish (T : Frequency n) (hT : T ∉ Set.range (frequency p)) (Z : Point n) :
    ∑ S : Sym n (ZMod p), mode T (shift Z S) = 0 := by
  simp_rw [mode_shift]
  rw [← Finset.mul_sum,vanish_digit T hT,mul_zero]

/-- The averaged expansion keeps exactly the frequencies divisible by p. -/
theorem average_fourier (f : Point n → ℂ) (Z : Point n) (c : Frequency n → ℂ)
    (hf : ∀ S : Sym n (ZMod p), HasSum (fun T => c T * mode T (shift Z S)) (f (shift Z S))) :
    HasSum (fun T => c (frequency p T) * mode T Z) (average p f Z) := by
  have h : HasSum (fun T => ∑ S : Sym n (ZMod p), c T * mode T (shift Z S))
      (∑ S : Sym n (ZMod p), f (shift Z S)) :=
    hasSum_sum (f := fun S T => c T * mode T (shift Z S)) (a := fun S => f (shift Z S))
      (fun S _ => hf S)
  have hr := ((frequency_injective p n).hasSum_iff
    (f := fun T => ∑ S : Sym n (ZMod p), c T * mode T (shift Z S)) (by
      intro T ht
      rw [← Finset.mul_sum,mode_vanish T ht,mul_zero])).mpr h
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [average,div_eq_mul_inv]
  convert hr.mul_right (((p:ℂ)^(n*(n+1)/2))⁻¹) using 1
  funext T
  simp only [Function.comp_apply,mode_shift_frequency,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,card_sym,ZMod.card,Nat.cast_pow]
  field_simp

/-- Arbitrary representatives of the integral double coset give the same
coefficient formula under the automorphy law at the translated points. -/
theorem operator_fourier (r : Orbits p n → Block n ℤ) (hr : ∀ o, r o ∈ o.val)
    (ψ : ZMod p →* ℂ) (k : ℤ) (f : Point n → ℂ) (Z : Point n) (c : Frequency n → ℂ)
    (ha : ∀ S : Sym n (ZMod p), AutomorphicAt ψ k f (shift Z S))
    (hf : ∀ S : Sym n (ZMod p), HasSum (fun T => c T * mode T (shift Z S)) (f (shift Z S))) :
    HasSum (fun T => c (frequency p T) * mode T Z) (operator r ψ k f Z) := by
  rw [operator_average r hr ψ k f Z ha]
  exact average_fourier _ _ _ hf

end RamifiedSiegelSeries.GlobalHecke
