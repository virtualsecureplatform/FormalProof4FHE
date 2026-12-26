import FormalProof4FHE.LWE.GSWOneCircularNativeParityCorrelation

/-! # Half-modulus changes of one active column -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativePublic (bump)
open NativeHalf (after applyStep halve roll)
open BooleanRestriction (Short Formula Average bitValue Tape sample)

/-! ## A column condition on raw LWE observers -/

section

variable {n m u : ℕ} {q : ℕ} {ε : ℝ}
local notation "Q" => ZMod q
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
open NativePublic (run)

/-- Each selected mask word can depend on its own single bit.
Responses and unselected words stay fixed. -/
def Slice (j : Pos) (e : Sel) (X : Bits u → Raw) :=
  (∀ x y, (X x).2 = (X y).2) ∧
  ∀ r c x y, (∀ i, e i = r → j = c → x i = y i) → (X x).1 r c = (X y).1 r c

def Quiet (j : Pos) (e : Sel) (ε : ℝ) (F : Test) :=
  ∀ X, Slice j e X → Corr ε (fun x ↦ Pr[= true | F (X x)].toReal)

variable {j : Fin m} {e : Fin u ↪ Fin n} {F : BatchTranscript (ZMod q) n m → ProbComp Bool}

theorem Slice.translate {X : Bits u → Raw} (h : Slice j e X) (Z : Raw) :
    Slice j e (fun x ↦ X x + Z) := by
  constructor
  · intro x y
    simp only [Prod.snd_add,h.1 x y]
  · intro r c x y ha
    simp only [Prod.fst_add,Matrix.add_apply,h.2 r c x y ha]

theorem Quiet.shift (h : Quiet j e ε F) (Z : Raw) : Quiet j e ε (NativePublic.shift Z F) :=
  fun _ hx ↦ h _ (hx.translate Z)

theorem Quiet.after (h : Quiet j e ε F) (a : Pos) (z : Q) : Quiet j e ε (NativeHalf.after F a z) :=
  h.shift (bump a z)

theorem Slice.halve {X : Bits u → Raw} (h : Slice j e X) (R : ℕ) (a : Pos) (b v : Bool) :
    Slice j e (fun x ↦ NativeHalf.halve R a b v (X x)) := by
  constructor
  · intro x y
    simp only [NativeHalf.halve,h.1 x y]
  · intro r c x y ha
    change roll a (X x).1 r c = roll a (X y).1 r c
    by_cases hc : c = a
    · subst c
      rw [NativeHalf.roll_at,NativeHalf.roll_at,h.2 _ _ _ _ ha]
    · rw [NativeHalf.roll_ne a _ hc,NativeHalf.roll_ne a _ hc,h.2 _ _ _ _ ha]

theorem Quiet.step (h : Quiet j e ε F) (R : ℕ) (a : Pos) : Quiet j e ε (applyStep R a F) := by
  intro X hx
  simp only [applyStep,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Corr.mean _ fun b ↦ Corr.mean _ fun v ↦ h _ (hx.halve R a b v)

end

/-! ## The half-modulus phase of selected active mask words -/

section

variable {n m u : ℕ} {q : ℕ} {ε : ℝ}
local notation "Q" => ZMod q
local notation "H" => q / 2
local notation "highBit" => ((q / 2 : ℕ) : ZMod q)
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Sel" => Fin u ↪ Fin n
open NativePublic (run)

open BooleanRestriction (spread_at)
open NativeHalf (top_zero top_or_zero)

noncomputable def vector (q : ℕ) (e : Sel) (x : Bits u) : Fin n → ZMod q := fun r ↦
  if BooleanRestriction.spread e x r then ((q/2:ℕ):ZMod q) else 0

noncomputable def column (q : ℕ) (e : Sel) (j : Pos) (x : Bits u) : Matrix (Fin n) (Fin m) (ZMod q) :=
  fun r a ↦ if j = a then vector q e x r else 0

theorem column_slice (e : Sel) (j : Pos) (A : Mask) (v : Body) :
    Slice j e (fun x ↦ (A + column q e j x,v)) := by
  refine ⟨fun _ _ ↦ rfl,?_⟩
  intro r c x y h
  simp only [Matrix.add_apply,column]
  split
  next hc => rw [vector,vector,spread_agree e r (x := x) (y := y) (fun i hi ↦ h i hi hc)]
  · rfl

theorem vector_toggle (he : q = 2*H) (e : Sel) (i : Fin u) (x : Bits u) :
    vector q e (toggle i x) = vector q e x + (Pi.single (e i) highBit : Fin n → Q) := by
  funext r
  rw [Pi.add_apply]
  by_cases hr : r = e i
  · subst r
    rw [Pi.single_eq_same]
    simp only [vector,spread_at,toggle_at]
    cases x i <;> simp [← two_mul,top_zero he]
  · have h : BooleanRestriction.spread e (toggle i x) r = BooleanRestriction.spread e x r :=
      spread_agree e r (fun a ha ↦ toggle_ne (fun h ↦ hr (ha.symm.trans (congrArg e h))) x)
    rw [Pi.single_eq_of_ne hr,add_zero,vector,vector,h]

noncomputable def phase (q : ℕ) (s : K) (e : Sel) (x : Bits u) : ZMod q :=
  binaryEmbed s ⬝ᵥ vector q e x

theorem phase_toggle (he : q = 2*H) (e : Sel) (s : K) (hs : ∀ i, s (e i) = true)
    (i : Fin u) (x : Bits u) : phase q s e (toggle i x) = phase q s e x + highBit := by
  rw [phase,vector_toggle he,dotProduct_add,dotProduct_single]
  simp [phase,binaryEmbed,hs]

theorem phase_double (he : q = 2*H) (e : Sel) (s : K) (x : Bits u) : 2 * phase q s e x = 0 := by
  unfold phase dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [mul_left_comm]
  unfold vector
  split <;> simp [top_zero he]

theorem phase_column (q : ℕ) (e : Sel) (s : K) (x : Bits u) (j : Pos) :
    binaryEmbed s ᵥ* column q e j x = Pi.single j (phase q s e x) := by
  funext c
  by_cases h : c = j
  · subst c
    simp [vecMul,column,phase]
  · simp [vecMul,column,Ne.symm h]

noncomputable def parity (q : ℕ) (s : K) (e : Sel) (x : Bits u) : ℝ :=
  if phase q s e x = 0 then 1 else -1

variable [NeZero q]

theorem top_ne (he : q = 2*H) : highBit ≠ 0 := by
  intro h
  have hq := NeZero.ne q
  have hh := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hh
  omega

theorem phase_cases (he : q = 2*H) (s : K) (e : Sel) (x : Bits u) :
    phase q s e x = 0 ∨ phase q s e x = highBit :=
  top_or_zero he _ (phase_double he e s x)

theorem parity_sign (he : q = 2*H) (s : K) (e : Sel) (hs : ∀ i, s (e i) = true) :
    Sign (parity q s e) := by
  constructor
  · intro x
    unfold parity
    split <;> norm_num
  · intro i _ x
    unfold parity
    rw [phase_toggle he e s hs]
    rcases phase_cases he s e x with h|h <;>
      simp [h,top_ne he,← two_mul,top_zero he]

end

/-! ## Controlling a response shift by mask parity -/

section

variable {n m u : ℕ} {q : ℕ} {ε : ℝ}
local notation "Q" => ZMod q
local notation "H" => q / 2
local notation "highBit" => ((q / 2 : ℕ) : ZMod q)
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Sel" => Fin u ↪ Fin n
open NativePublic (run)

open BooleanRestriction (spread_at)
open NativeHalf (top_zero top_or_zero)

variable [NeZero q]
local notation "IID" => ProbComp.sampleIID m

noncomputable def accept (F : Test) (X : Raw) := Pr[= true | F X].toReal

omit [NeZero q] in
theorem twice (he : q = 2*H) (j : Pos) (X : Raw) :
    X + bump j highBit + bump j highBit = X := by
  have h : (bump j highBit + bump j highBit : Raw) = 0 := by
    have hz : highBit + highBit = 0 := by rw [← two_mul,top_zero he]
    simp [bump,← Pi.single_add,hz]
  rw [add_assoc,h,add_zero]

omit [NeZero q] in
theorem response (j : Pos) (s : K) (e : Sel) (A : Mask) (v : Body) (x : Bits u) :
    (A + column q e j x,binaryEmbed s ᵥ* (A + column q e j x) + v) =
      (A + column q e j x,binaryEmbed s ᵥ* A + v) + bump j (phase q s e x) := by
  simp only [bump,Prod.mk_add_mk,add_zero,vecMul_add,phase_column]
  rw [add_right_comm _ _ v]

noncomputable def game (j : Pos) (s : K) (e : Sel) (F : Test) (A : Mask) (v : Body)
    (x : Bits u) := accept F
      (A + column q e j x,binaryEmbed s ᵥ* (A + column q e j x) + v)

theorem factor (he : q = 2*H) (j : Pos) (s : K) (e : Sel) (F : Test) (A : Mask) (v : Body)
    (x : Bits u) :
    game j s e F A v x - game j s e (after F j highBit) A v x =
      parity q s e x * accept F (A + column q e j x,binaryEmbed s ᵥ* A + v) -
      parity q s e x * accept (after F j highBit) (A + column q e j x,binaryEmbed s ᵥ* A + v) := by
  simp only [game,response,accept,after,parity]
  rcases phase_cases he s e x with h|h
  · have hz : (bump j (0:Q) : Raw) = 0 := by simp [bump]
    simp [h,hz]
  · simp only [h,twice he,ite_eq_right (top_ne he)]
    ring

theorem compare_body (he : q = 2*H) (j : Pos) (s : K) (e : Sel) (hs : ∀ i, s (e i) = true)
    (F : Test) (hf : Quiet j e ε F) (A : Mask) (v : Body) :
    |(𝔼 x, game j s e F A v x) - 𝔼 x, game j s e (after F j highBit) A v x| ≤ 2*ε := by
  rw [← Finset.expect_sub_distrib]
  simp only [factor he,Finset.expect_sub_distrib]
  rw [two_mul]
  have h := parity_sign he s e hs
  have ht := column_slice e j A (binaryEmbed s ᵥ* A + v)
  exact (abs_sub _ _).trans (add_le_add (hf _ ht _ h) (hf.after j highBit _ ht _ h))

theorem game_avg (χ : ProbComp Q) (j : Pos) (s : K) (e : Sel) (F : Test) :
    run χ s 0 F = 𝔼 A : Mask, expectation (IID χ) fun v ↦ 𝔼 x, game j s e F A v x := by
  simp only [HelperEntropy.exchange]
  rw [Finset.expect_comm]
  symm
  refine Eq.trans ?_ (Finset.expect_const (show (Finset.univ : Finset (Bits u)).Nonempty from
    Finset.univ_nonempty) (run χ s 0 F))
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,add_zero]
  exact Fintype.expect_equiv (Equiv.addRight (column q e j x)) _ _ fun _ ↦ rfl

theorem compare_top (he : q = 2*H) (χ : ProbComp Q) (j : Pos) (s : K) (e : Sel)
    (hs : ∀ i, s (e i) = true) (F : Test) (hf : Quiet j e ε F) :
    |run χ s 0 F - run χ s 0 (after F j highBit)| ≤ 2*ε := by
  rw [game_avg χ j s e,game_avg χ j s e]
  exact uniform_average _ _ fun A ↦ iid_average _ _ _ fun v _ ↦ compare_body he j s e hs F hf A v

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeParity
