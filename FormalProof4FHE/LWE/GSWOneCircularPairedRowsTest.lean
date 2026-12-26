import FormalProof4FHE.LWE.GSWOneCircularPairedRowsBound

/-! # Gate counts for replacing either public matrix -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedRows

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeBias (uniform_average iid_average coins columns row replace)
open Restriction (Masks)
open Sketch (accept)
open BoundedMoment
open Extrapolate (score)
open HelperEntropy (exchange)
open StoredParity.Circuit.Correction.Affine.Lossy.Gates (dotCost rowCost linear shifted)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open PairedCompression (embed SmallEntries)

/-! ## Individual entries in the public row tests -/

section

variable {n d q m w : ℕ} [NeZero q]
local notation "Rows" => Fin n → Bits d × (Fin m → ZMod q) × (Fin m → ZMod q)
local notation "Raw" => BatchTranscript (ZMod q) d m
local notation "Mat" => Masks q n m
local notation "Key" => Fin n → Fin d → ZMod q
local notation "ordinary" => batch q d m w

def rowBudget (d w : ℕ) := dotCost d w 0 + rowCost d w + adder w

theorem replace_word (hq : q = 2^w) (i : Fin n) (x : Rows) (j : Fin n) (l : Fin m) :
    Has ordinary w (fun z : Raw ↦ replace i x z j l) (rowCost d w) := by
  by_cases hj : j = i
  · simp only [replace,hj,ite_true]
    exact (input.body l).budget (Nat.zero_le _)
  simp only [replace,hj,ite_false]
  by_cases ht : j.val < i.val
  · simp only [ht,ite_true,NativeBias.row]
    exact shifted hq (binaryEmbed (x j).1) (fun _ ↦ (x j).2.1) (fun _ ↦ constant _) l
  simp only [ht,ite_false]
  exact (constant _).budget (Nat.zero_le _)

def summed (T : Key) (i : Fin n) (x : Rows) (z : Raw) : Mat :=
  Matrix.of T * z.1 + Matrix.of (replace i x z)

theorem summed_word (hq : q = 2^w) (T : Key) (i : Fin n) (x : Rows)
    (j : Fin n) (l : Fin m) :
    Has ordinary w (fun z : Raw ↦ summed T i x z j l) (rowBudget d w) :=
  plus hq (linear hq (fun z : Raw ↦ z.1) input.mask (T j) l)
    (replace_word hq i x j l)

end

/-! ## Building both input masks from either single-row challenge -/

section

variable {n d q m w : ℕ} [NeZero q]
local notation "Key" => Fin n → Fin d → ZMod q
local notation "Row" => Fin n
local notation "Mask" => Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Base" => Masks q d m
open PairedCompression
local notation "First" => Fin n → Bits d ×
  (Fin ((d+1)*m) → ZMod q) × (Fin ((d+1)*m) → ZMod q)
local notation "Second" => Fin n → Bits d ×
  (Fin ((n+1)*m) → ZMod q) × (Fin ((n+1)*m) → ZMod q)
local notation "Src" => BatchTranscript (ZMod q) d ((d+1)*m)
local notation "New" => BatchTranscript (ZMod q) d ((n+1)*m)
local notation "Ain" => batch q d ((d+1)*m) w
local notation "Bin" => batch q d ((n+1)*m) w
local notation "Idx" => Fin ((n+1)*m)
local notation "RowCost" => rowBudget d w

def entryBudget (d w : ℕ) := rowBudget d w + (dotCost d w (rowBudget d w) + 0 + adder w)

local notation "EntryCost" => entryBudget d w

def Encodes {X : Type} (R : Signals X) (w b : ℕ) (B : X → Mask) (M : X → Wide) :=
  (∀ i c, Has R w (fun x ↦ B x i c) b) ∧ ∀ i j, Has R w (fun x ↦ M x i j) b

theorem across_word (hq : q = 2^w) (a : Base) (T : Key) (i : Row) (x : First)
    (j : Fin d) (l : Idx) :
    Has Ain w (fun z : Src ↦ across a (summed T i x z) j l) RowCost := by
  obtain ⟨⟨r,c⟩,rfl⟩ := (NativeCoupled.index n m).surjective l
  cases r with
  | none =>
    simp [across,pack]
    exact (constant _).budget (Nat.zero_le _)
  | some r =>
    simp [across,pack,PairedCompression.flip]
    exact summed_word hq T i x r (NativeCoupled.index d m (some j,c))

theorem initial_inputs (hq : q = 2^w) (a : Base) (y : Second) (T : Key) (i : Row) (x : First) :
    Encodes Ain w EntryCost (fun z : Src ↦ (pack.symm (summed T i x z)).1)
      (fun z ↦ embed (factor y) * across a (summed T i x z) + errors y) := by
  constructor
  · intro j c
    exact (summed_word hq T i x j (NativeCoupled.index d m (none,c))).budget
      (Nat.le_add_right _ _)
  intro j l
  have ht := linear hq (fun z : Src ↦ across a (summed T i x z))
    (across_word hq a T i x) (binaryEmbed (factor y j)) l
  exact (plus hq ht (constant (errors y j l))).budget (Nat.le_add_left _ _)

theorem last_inputs (hq : q = 2^w) (B : Mask) (i : Row) (x : Second) :
    Encodes Bin w EntryCost (fun _ : New ↦ B) (fun z ↦ Matrix.of (replace i x z)) := by
  constructor
  · exact fun _ _ ↦ (constant _).budget (Nat.zero_le _)
  intro j l
  exact (replace_word hq i x j l).budget (by unfold entryBudget rowBudget; omega)

end

/-! ## Building the observer of both complete batches -/

section

variable {n d q m w : ℕ} [NeZero q]
local notation "K" => Bits n
local notation "Row" => Fin n
local notation "Mask" => Masks q n m
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
open PairedCompression
local notation "Test" => Masks q n m → Masks q n ((n+1)*m) → ProbComp Bool
local notation "Out" => NativeCoupled.joint (batch q n ((n+1)*m) w)
local notation "Idx" => Fin ((n+1)*m)

def view (E : Box) (F : Reader) (s t : K) (e f : Long) : Test := fun B M ↦
  observe E F B M (binaryEmbed s ᵥ* (M - correction E) + e)
    (binaryEmbed t ᵥ* other B M + f)

variable {X : Type} {R : Signals X} {b : ℕ}

omit [NeZero q] in
theorem outer (B : X → Mask) (M : X → Wide) (h : Encodes R w b B M) (i : Row) (j : Idx) :
    Has R w (fun x ↦ other (B x) (M x) i j) b := by
  obtain ⟨⟨l,c⟩,rfl⟩ := (NativeCoupled.index n m).surjective j
  cases l with
  | none =>
    simpa only [other,NativeCoupled.layout,NativeCoupled.entry,Equiv.coe_fn_mk,
      Matrix.of_apply,Equiv.symm_apply_apply,Option.elim_none] using h.1 i c
  | some l =>
    simp only [other,NativeCoupled.layout,NativeCoupled.entry,Equiv.coe_fn_mk,
      Matrix.of_apply,Equiv.symm_apply_apply,Option.elim_some,
      NativeCoupled.unfoldMask,PairedCompression.flip]
    exact h.2 l (NativeCoupled.index n m (some i,c))

def vectorBudget (n w b : ℕ) := b + (dotCost n w b + 0 + adder w)

theorem vector (hq : q = 2^w) (A : X → Wide)
    (h : ∀ i j, Has R w (fun x ↦ A x i j) b) (s : K) (e : Long) :
    BatchSize R w (fun x ↦ (A x,binaryEmbed s ᵥ* A x + e)) (vectorBudget n w b) := by
  constructor
  · exact fun i j ↦ (h i j).budget (Nat.le_add_right _ _)
  intro j
  exact (plus hq (linear hq A h (binaryEmbed s) j) (constant (e j))).budget
    (Nat.le_add_left _ _)

def sideCost (n m w b : ℕ) := (n+1)*((n+1)*m)*w*vectorBudget n w (b+adder w)

theorem compile (hq : q = 2^w) (B : X → Mask) (M : X → Wide) (h : Encodes R w b B M)
    (E : Box) (F : Reader) {p : ℕ} (hf : Mixture Out F p) (s t : K) (e f : Long) :
    Mixture R (fun x ↦ view E F s t e f (B x) (M x))
      (sideCost n m w b + sideCost n m w b + p) := by
  have hl := vector hq (R := R) (b := b+adder w) (fun x ↦ M x - correction E)
    (fun i j ↦ by
      simp only [Matrix.sub_apply,sub_eq_add_neg]
      exact plus hq (h.2 i j) (constant _)) s e
  have hr := vector hq (R := R) (b := b+adder w) (fun x ↦ other (B x) (M x))
    (fun i j ↦ (outer B M h i j).budget (Nat.le_add_right _ _)) t f
  exact NativeCoupled.compose _ (NativeCoupled.pair _ _ (bundle hl) (bundle hr)) hf

end

/-! ## The cost of both reductions in ordinary binary LWE circuits -/

section

variable {n d q m w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Box" => Fin n → Masks q n m
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
open PairedCompression
local notation "Out" => NativeCoupled.joint (batch q n ((n+1)*m) w)

def circuitCost (n d m w : ℕ) :=
  sideCost n m w (entryBudget d w) + sideCost n m w (entryBudget d w)

def SingleBound (χ : ProbComp Q) (d l w b : ℕ) (δ : ℝ) :=
  ∀ J, Mixture (batch q d l w) J b →
    LearningWithErrors.realAdvantage (binary d l χ) J ≤ δ

theorem mask_security (hq : q = 2^w) (χ : ProbComp Q) (E : Box) (F : Reader)
    (s t : K) (e f : Long) {p : ℕ} (hf : Mixture Out F p) {δ : ℝ}
    (h₁ : SingleBound χ d ((d+1)*m) w (circuitCost n d m w + p) δ)
    (h₂ : SingleBound χ d ((n+1)*m) w (circuitCost n d m w + p) δ) :
    |reduced d χ (view E F s t e f) - genuine (view E F s t e f)| ≤ n*δ + n*δ := by
  refine reduce_bound χ _ ?_ ?_
  · intro a y T i x
    exact h₁ _ (compile hq _ _ (initial_inputs hq a y T i x) E F hf s t e f)
  intro B i x
  exact h₂ _ (compile hq _ _ (last_inputs hq B i x) E F hf s t e f)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedRows
