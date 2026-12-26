import FormalProof4FHE.LWE.GSWOneCircularNativeRoundingGrid

/-! # Public translations that condition on a secret bit -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open StoredParity.Circuit.Correction (Batch)
open StoredParity.Circuit.Correction.Affine (Secret)
open StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open IntervalCover.Circuit.Gates.Decode (unpack)
open Extrapolate (score)
open Sketch (accept)

/-! ## Conditioning on one bit in either experiment -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Secret k
local notation "S" => ZMod (radixSize k)
local notation "sMask" => Matrix (Fin N) (Fin M) (ZMod (radixSize k))
local notation "sBody" => Fin M → ZMod (radixSize k)
local notation "SmallBatch" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k)
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool
local notation "pivot" => Fin (dimension k)

def add (f : Fn) (z : SmallBatch) : Fn := fun X ↦ f (X + z)

def correction (c : Bool) (a : sBody) : sBody := if c then a else -a

def mark (i : pivot) (c : Bool) (a : sBody) : SmallBatch :=
  (Sketch.patch i (correction k c a),if c then a else 0)

theorem phase_add (s : Ks) (A : sMask) (i : pivot) (a : sBody) :
    phaseLow k s (A + Sketch.patch i a) = phaseLow k s A + if s i then a else 0 := by
  have h := Sketch.translate (AddMonoidHom.id (Fin M → S)) (reducedSignal k) A s i a
  exact h

/-- Both the complete response and its rounded version use the same mask shift.
On a disagreement the response, conditional on the new mask, gains a
uniform offset. -/
structure Window where
  project : (sBody) → sBody
  move : (sBody) → sBody
  shift : ∀ x y, project (x + move y) = project x + move y
  closed : ∀ x y, move (x + move y) = move x + move y
  inside : ∀ x, ∃ z, project x = move z

variable (W : Window k)
noncomputable def base (f : Fn) := 𝔼 A : sMask, 𝔼 y, yes (f (A,W.move y))
noncomputable def shifted (s : Ks) (e : sBody) (f : Fn) :=
  𝔼 A, yes (f (A,W.project (phaseLow k s A + e)))

theorem uniform_move (P : (sBody) → ℝ) (z : sBody) :
    (𝔼 x, P (W.move x + W.move z)) = 𝔼 x, P (W.move x) := by
  simp_rw [← W.closed]
  exact addRight (fun x ↦ P (W.move x)) _

theorem base_shift (f : Fn) (i : pivot) (c : Bool) (z : sBody) :
    base k W (add k f (mark k i c (W.move z))) = base k W f := by
  let a := Sketch.patch i (correction k c (W.move z))
  refine Fintype.expect_equiv (Equiv.addRight a) _ _ ?_
  intro A
  change (𝔼 y, yes (f (A + a,W.move y + if c then W.move z else 0))) =
    𝔼 y, yes (f (A + a,W.move y))
  cases c
  · simp
  exact uniform_move k W (fun b ↦ yes (f (A+a,b))) z

theorem mark_value (s : Ks) (e : sBody) (i : pivot) (c : Bool) (z : sBody) (A : sMask) :
    W.project (phaseLow k s A + e) + (mark k i c (W.move z)).2 =
    W.project (phaseLow k s (A + (mark k i c (W.move z)).1) + e) +
      if s i = c then 0 else W.move z := by
  have hs (x : sBody) :
      W.project (x - W.move z) + W.move z = W.project x := by
    rw [← W.shift, sub_add_cancel]
  simp only [mark,phase_add,correction]
  cases s i <;> cases c <;> simp [add_right_comm (phaseLow k s A) _ e,
    W.shift,← sub_eq_add_neg]
  rw [show phaseLow k s A - W.move z + e = phaseLow k s A + e - W.move z by abel,hs]

theorem shift_score (s : Ks) (e : sBody) (f : Fn) (i : pivot) (c : Bool) (z : sBody) :
    shifted k W s e (add k f (mark k i c (W.move z))) =
      𝔼 A, yes (f (A,W.project (phaseLow k s A + e) +
        if s i = c then 0 else W.move z)) := by
  refine Fintype.expect_equiv (Equiv.addRight (mark k i c (W.move z)).1) _ _ ?_
  intro A
  simp only [add,Equiv.coe_addRight]
  exact congrArg (fun b ↦ yes (f (A + (mark k i c (W.move z)).1,b)))
    (mark_value k W s e i c z A)

theorem shifted_mean (s : Ks) (e : sBody) (f : Fn) (i : pivot) (c : Bool) :
    (𝔼 z, shifted k W s e (add k f (mark k i c (W.move z)))) =
      if s i = c then shifted k W s e f else base k W f := by
  simp_rw [shift_score]
  rw [Finset.expect_comm]
  by_cases he : s i = c
  · simp [he,shifted]
  simp only [ite_eq_right he]
  apply Finset.expect_congr rfl
  intro A _
  obtain ⟨b,hb⟩ := W.inside (phaseLow k s A + e)
  simp only [hb,add_comm (W.move b)]
  exact uniform_move k W (fun y ↦ yes (f (A,y))) b

end

/-! ## Exact conditioning for the noisy and rounded scores -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "Ks" => Secret k
local notation "sBody" => Fin M → ZMod (radixSize k)
local notation "SmallBatch" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k)
local notation "Fn" => BatchTranscript (ZMod (radixSize k)) (dimension k) (count k) → Bool
local notation "pivot" => Fin (dimension k)

local notation "Rate" => ((SmallBatch) → Bool) → (Secret k) → ℝ

def plain : Window k where
  project := id
  move := id
  shift _ _ := rfl
  closed _ _ := rfl
  inside x := ⟨x,rfl⟩

def snapped (hk : 1 ≤ k) : Window k where
  project := gridBody k
  move := clear k
  shift x y := by
    have he : offsetIndex k (x + clear k y) = offsetIndex k x := by
      funext j
      simp only [offsetIndex,low_add k hk,low_clear k hk,add_zero]
    rw [gridBody,gridBody,he]
    abel
  closed x y := clear_plus k hk x _ (low_clear k hk y)
  inside x := by
    refine ⟨gridBody k x, ?_⟩
    rw [clear,grid_zero k hk]
    simp [show liftBody k 0 = 0 from by funext j; simp [liftBody]]

def Selects (L : Rate) : Prop :=
  ∀ i : pivot, ∀ c : Bool, ∃ T : (sBody) → SmallBatch, ∀ f s,
    (𝔼 z, L (add k f (T z)) s) = if s i = c then L f s else 0

theorem snaps (hk : 1 ≤ k) (f : Fn) (s : Ks) :
    response k f s = shifted k (snapped k hk) s 0 f - base k (snapped k hk) f := by
  simp only [response,shifted,snapped,add_zero]
  rfl

theorem response_selects (hk : 1 ≤ k) : Selects k (response k) := by
  intro i c
  let W := snapped k hk
  refine ⟨fun z ↦ mark k i c (W.move z), fun f s ↦ ?_⟩
  simp only [snaps k hk,← show W = snapped k hk from rfl,
    Finset.expect_sub_distrib,shifted_mean,base_shift,
    Finset.expect_const Finset.univ_nonempty]
  split <;> simp

theorem compact_eq (f : Fn) (s : Ks) :
    compact k f s = (𝔼 a, shifted k (plain k) s (dyadicError k a) f) - base k (plain k) f := by
  rw [compact,prod]
  simp only [prob,dyadicKey,Span.bind_E,expectation_pure,avg,shifted]
  rw [Finset.expect_comm]
  rfl

theorem compact_selects : Selects k (compact k) := by
  intro i c
  let W := plain k
  refine ⟨fun z ↦ mark k i c (W.move z), fun f s ↦ ?_⟩
  simp only [compact_eq,← show W = plain k from rfl,Finset.expect_sub_distrib,
    base_shift,Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_comm]
  simp_rw [shifted_mean]
  by_cases he : s i = c <;> simp [he]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRounding
