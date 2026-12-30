import FormalProof4FHE.LWE.GSWOneCircularColumnCostCircuit
import FormalProof4FHE.LWE.GSWOneCircularSparseShiftCircuit

/-! # Following each GSW input bit to its high word -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LiftAccess
open OracleComp Matrix
open scoped FormalProof4FHE
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWAccumulator GSWMasking
open Finset
open Restriction (Masks)
open PublicChallenge (levels entry)
open LiftView (select couple)
open LiftGates (showPair)
open FixedInputs (Flat)
open Switch.Slice.Partial.Graph.Gates (determines)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "q" => modulus k
local notation "Obs" => HelperEntropy.Observation k
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
variable (χ : ProbComp (ZMod (modulus k)))
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)
local notation "I" => Fin (publicSamples k) → Bool
variable {u v r d l w : ℕ} [NeZero u] [NeZero v]
local notation "Seed" => FreshLift.Coins u N M C r (I)
variable {t : ℕ}
local notation "High" => BatchTranscript (ZMod v) N (M+C)
local notation "Signal" => Input → Bool
local notation "Loc" => Option (Fin N) × Fin (M+C)
local notation "g" => native k
local notation "Layout" => (Fin d ⊕ Fin (N-d) ≃ Fin N)
local notation "Address" => Option (Fin (N-d) × Fin (M+C))
local notation "Reads" => Finset ((Input) → Bool)
local notation "Sample" => BatchTranscript (ZMod v) d (M+C)
local notation "Exterior" => Masks v (N-d) (M+C)

/-! ## The source position of a lifted key or challenge bit -/

def inputView (z : Obs) (Z : Seed) (X : High) : Input :=
  Function.uncurry (couple k z) (FreshLift.build q (select k) Z X)

def sample (a : Loc) (X : High) : ZMod v :=
  match a.1 with
  | none => X.2 a.2
  | some i => X.1 i a.2

/-- Fix the input coordinate before choosing any coins or offset. -/
def ReadsAt (f : Signal) (a : Loc) :=
  ∀ {u v r : ℕ} (z : Obs)
    (Z : FreshLift.Coins u N M C r (I)) (X Y : BatchTranscript (ZMod v) N (M+C)),
    sample k a X = sample k a Y → f (inputView k z Z X) = f (inputView k z Z Y)

theorem locate (f : Signal) (hf : f ∈ PublicChallenge.inputs k) : ∃ a, ReadsAt k f a := by
  rcases hf with ⟨f,hf,rfl⟩ | ⟨⟨m,i,j⟩,h,rfl⟩
  · obtain ⟨_,⟨⟨i,j,h⟩,rfl⟩,rfl⟩ := hf
    refine ⟨(i,Fin.castAdd C j),?_⟩
    intro u v r z Z X Y he
    simp only [Function.comp_apply,inputView,Function.uncurry,couple,readView_storeTranscript]
    cases i <;> simp only [sample] at he <;>
      simp only [bit,FreshLift.build,NativeResize.widen,NativeResize.merge,HelperEntropy.join,
        Prod.fst_add,Prod.snd_add,Matrix.add_apply,Matrix.of_apply,Pi.add_apply,SplitLift.take,he]
  refine ⟨(Fin.cases none some i,Fin.natAdd M j),?_⟩
  intro u v r z Z X Y he
  simp only [entry,inputView,Function.uncurry,couple,ciphertextFromCore,
    ciphertextView_storeCiphertext, Matrix.add_apply, Matrix.of_apply, LiftView.core]
  cases i using Fin.cases <;> simp only [Fin.cases_zero,Fin.cases_succ,sample] at he <;>
    simp only [Fin.cases_zero,Fin.cases_succ,FreshLift.build,NativeResize.widen,NativeResize.merge,
      HelperEntropy.join,Matrix.of_apply,Pi.add_apply,SplitLift.take,he]

/-! ## Classifying the mask positions read by a fixed support -/

def outer (e : Layout) (a : Loc) : Address :=
  match a.1 with
  | none => none
  | some i =>
    match e.symm i with
    | .inl _ => none
    | .inr j => some (j,a.2)

noncomputable def tag (e : Layout) (f : Signal) : Address :=
  if h : f ∈ PublicChallenge.inputs k then outer k e (Classical.choose (locate k f h)) else none

theorem linked (e : Layout) {f : Signal} (hf : f ∈ PublicChallenge.inputs k) :
    ∃ a, ReadsAt k f a ∧ tag k e f = outer k e a := by
  refine ⟨_,Classical.choose_spec (locate k f hf),?_⟩
  simp [tag,hf]

omit [NeZero u] [NeZero v] in
theorem observed (e : Layout) {f : Signal} (V : Reads)
    (hv : (↑V : Signals (Input)) ⊆ PublicChallenge.inputs k) (hd : determines V {f})
    (z : Obs) (Z : Seed) (X Y : High) (hy : X.2 = Y.2)
    (ha : ∀ i j, X.1 (e (.inl i)) j = Y.1 (e (.inl i)) j)
    (hb : ∀ i j, some (i,j) ∈ V.image (tag k e) → X.1 (e (.inr i)) j = Y.1 (e (.inr i)) j) :
    f (inputView k z Z X) = f (inputView k z Z Y) := by
  refine hd _ _ ?_ f (by simp)
  intro g' hg
  obtain ⟨⟨i,j⟩,hh,ht⟩ := linked k e (hv hg)
  apply hh z Z
  cases i with
  | none => exact congrFun hy j
  | some i =>
    obtain ⟨a,rfl⟩ := e.surjective i
    cases a with
    | inl a => exact ha a j
    | inr a =>
      apply hb a j
      exact mem_image.mpr ⟨g',hg,ht.trans (by simp [outer])⟩

/-! ## The same positions stay fixed after inserting columns -/

omit [NeZero u] [NeZero v] in
theorem fixed (e : Layout) (x : Bits (N-d)) (B : Exterior) (z : Obs) (Z : Seed)
    {Y : Type} (F : Y → Sample) {f : Signal} (hf : f ∈ PublicChallenge.inputs k)
    {i : Fin (N-d)} {j : Fin (M+C)} (h : tag k e f = some (i,j)) :
    Flat (f ∘ showPair k e x B z Z ∘ F) := by
  obtain ⟨⟨a,c⟩,hh,ht⟩ := linked k e hf
  rw [ht] at h
  refine ⟨f (showPair k e x B z Z 0),fun y ↦
    hh z Z (BlockLWE.install e x B (F y)) (BlockLWE.install e x B 0) ?_⟩
  cases a with
  | none => simp [outer] at h
  | some a =>
    obtain ⟨p,rfl⟩ := e.surjective a
    cases p with
    | inl r => simp [outer] at h
    | inr r =>
      change Sum.elim (F y).1 B (e.symm (e (.inr r))) c =
        Sum.elim (0 : Sample).1 B (e.symm (e (.inr r))) c
      rw [e.symm_apply_apply]
      rfl

omit [NeZero v] in
theorem respects (u r : ℕ) [NeZero u] (e : Layout) {f : Signal} (V : Reads)
    (hv : (↑V : Signals (Input)) ⊆ PublicChallenge.inputs k) (hd : determines V {f}) (z : Obs) :
    MaskRefresh.Observes («q» := v) e (fun i j ↦ some (i,j) ∈ V.image (tag k e))
      (FreshLift.run u r (select k)
        (fun X Y ↦ pure (f (couple k z X Y)))) := by
  intro X Y hy ha hb
  unfold FreshLift.run
  exact congrArg (fun H ↦ ($ᵗ (FreshLift.Coins u N M C r (I))) >>= H)
    (funext fun Z ↦ congrArg pure (observed k e V hv hd z Z X Y hy ha hb))

end

end FormalProof4FHE.LWE.GSWOneCircular.LiftAccess
