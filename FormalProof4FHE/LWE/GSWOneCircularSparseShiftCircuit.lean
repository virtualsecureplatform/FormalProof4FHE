import FormalProof4FHE.LWE.GSWOneCircularShiftWordsCircuit

/-! # Compiling the sparse key translation and both challenge ciphertexts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseShift
open Matrix
open scoped FormalProof4FHE
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWAccumulator GSWMasking
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Finset
open Restriction (Masks)
open NativeInterior (outside)
open PublicChallenge (levels entry)
open LiftView (select couple)
open IntervalCover (errors)
open TicketShift (label)
open ShiftWords (fields outputs Sparse)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
open LiftGates (showPair)

/-! ## The correction changes at most one mask entry per column -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "R" => ZMod (modulus k)
local notation "Row" => Fin (dimension k+1)
local notation "Col" => Fin ((dimension k+1) * (levels k))
variable (χ : ProbComp (ZMod (modulus k)))
local notation "M" => count k

variable {u v r d l w : ℕ} [NeZero u] [NeZero v]

def keyOffset (z : Obs) (j : Fin M) : Option (Fin N) → R
  | none => z.2 j
  | some i => z.1 i j

theorem zero : Sparse (keyOffset k 0) := fun _ ↦ ⟨none,fun _ _ ↦ rfl⟩

theorem linear (T : Finset (Fin N)) (a : NativeHints.Label k T) (h : Fin N × Row) :
    ∃ r : Fin N, ∀ i, i ≠ r → NativeHints.linear k T a h i = 0 := by
  rcases h with ⟨u,v⟩
  cases v using Fin.cases with
  | zero => exact ⟨u,fun i hi ↦ Pi.single_eq_of_ne hi _⟩
  | succ j =>
    simp only [NativeHints.linear,Fin.cases_succ]
    split
    · exact ⟨u,fun i hi ↦ Pi.single_eq_of_ne hi _⟩
    split
    · exact ⟨u,fun i hi ↦ Pi.single_eq_of_ne hi _⟩
    · exact ⟨j,fun i hi ↦ Pi.single_eq_of_ne hi _⟩

theorem single_row (j : Fin M) :
    ∃ a : Option (Fin N × Row), ∀ h, some h ≠ a → gadgetBlock k j h = 0 := by
  unfold count errorCount at j
  cases j using Fin.addCases with
  | left j =>
    refine ⟨none,fun _ _ ↦ ?_⟩
    simp [gadgetBlock,count,errorCount]
  | right j =>
    let a := selfKeyPosition N (levels k) j
    refine ⟨some (a.1,a.2.1),fun i hi ↦ ?_⟩
    simp only [gadgetBlock,count,errorCount,Fin.addCases_right]
    exact Pi.single_eq_of_ne (fun h ↦ hi (congrArg some h)) _

/-- The control correction is a product of two matrices with at
most one nonzero entry per row, followed by a transpose. -/
theorem key (T : Finset (Fin N)) (s : Ks) :
    Sparse (keyOffset k (outside k (fun _ ↦ T) s)) := by
  intro j
  let a := NativeHints.record k T s
  obtain ⟨p,hp⟩ := single_row k j
  cases p with
  | none =>
    refine ⟨none,fun i _ ↦ ?_⟩
    change -((gadgetBlock k * NativeHints.linear k T a) j i) = 0
    rw [Matrix.mul_apply]
    simp [show ∀ h, gadgetBlock k j h = 0 from fun h ↦ hp h (by simp)]
  | some p =>
    obtain ⟨r,hr⟩ := linear k T a p
    refine ⟨some r,fun i hi ↦ ?_⟩
    change -((gadgetBlock k * NativeHints.linear k T a) j i) = 0
    rw [Matrix.mul_apply,neg_eq_zero]
    refine sum_eq_zero fun h _ ↦ ?_
    by_cases he : h = p
    · rw [he, hr i (fun h ↦ hi (congrArg some h)), mul_zero]
    · rw [hp h (fun h ↦ he (Option.some.inj h)),zero_mul]

def cipherOffset (bit : Bool) (j : Col) : Option (Fin N) → R
  | none => gadgetOffset g (dimension := N) bit j 0
  | some i => gadgetOffset g (dimension := N) bit j i.succ

theorem cipher (bit : Bool) : Sparse (cipherOffset k bit) := by
  intro j
  let a : Row := (finProdFinEquiv.symm j).1
  refine ⟨Fin.cases none some a,fun i hi ↦ ?_⟩
  have h : i.succ ≠ a := fun he ↦ hi (by rw [← he,Fin.cases_succ])
  simp only [cipherOffset,gadgetOffset,Matrix.smul_apply,GSWGadget.gadget]
  rw [ite_eq_right h,smul_zero]

end

/-! ## Wiring the key and ciphertext from the shared words -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "q" => modulus k
local notation "S" => StoredParity.Circuit.wires k
local notation "view" => StoredParity.Circuit.View k
local notation "Row" => Fin (dimension k+1)
local notation "Col" => Fin ((dimension k+1) * (levels k))
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
variable (χ : ProbComp (ZMod (modulus k)))
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)

variable {u v r d l w : ℕ} [NeZero u] [NeZero v]
local notation "SG" => batch v d (M+C) w

variable (hu : u = 2^l) (hv : v = 2^w) (hq : modulus k = u*v) (hw : width k = l+w)
  (e : Fin d ⊕ Fin (dimension k-d) ≃ Fin (dimension k)) (x : Bits (dimension k-d))
  (B : Masks v (dimension k-d) (count k + (dimension k+1) * levels k))
  (z : HelperEntropy.Observation k)
  (Z : FreshLift.Coins u (dimension k) (count k) ((dimension k+1) * levels k)
    r (Fin (publicSamples k) → Bool))

def keyFields := fields e x B (Fin.castAdd C) Z.1 (errors r Z.2.2.1) (keyOffset k z)

def cipherFields (bit : Bool) := fields e x B (Fin.natAdd M) Z.2.1
  (fun j ↦ label q Z.2.2.1 (select k (Z.2.2.2 j))) (cipherOffset k bit)

omit [NeZero u] [NeZero v] in
theorem key_wire (f : view → Bool) (hf : f ∈ S) :
    (fun X ↦ f (showPair k e x B z Z X).1) ∈ outputs W (keyFields k e x B z Z) := by
  obtain ⟨_,⟨⟨i,j,h⟩,rfl⟩,rfl⟩ := hf
  simp only [showPair,Function.uncurry,couple,Function.comp_def,readView_storeTranscript]
  have hh := ShiftWords.wire (keyFields k e x B z Z) j i h
  cases i <;> exact hh

omit [NeZero u] [NeZero v] in
theorem cipher_wire (bit : Bool) (i : Row) (j : Col) (h : Fin W) :
    (fun X ↦ (word W (entry k (bit,i,j) (showPair k e x B z Z X))).getLsbD h.val) ∈
      outputs W (cipherFields k e x B Z bit) := by
  simp only [entry,showPair,Function.uncurry,couple,ciphertextFromCore,
    ciphertextView_storeCiphertext,Matrix.add_apply,Matrix.of_apply]
  have hh := ShiftWords.wire (cipherFields k e x B Z bit) j (Fin.cases none some i) h
  cases i using Fin.cases <;> exact hh

/-- Two words per column, with both candidate messages present. -/
def cost (w : ℕ) := M*(2*w+2*w) + (C*(2*w+2*w) + C*(2*w+2*w))

include hu hv hq hw

theorem prepare (hz : Sparse (keyOffset k z)) :
    Builds SG (pull (showPair k e x B z Z) (PublicChallenge.inputs k)) (cost k w) := by
  have hk : Builds SG (outputs W (keyFields k e x B z Z)) (M*(2*w+2*w)) :=
    ShiftWords.table hu hv hq hw _ _ _ _ _ _ _ hz
  have hc (bit : Bool) :
      Builds SG (outputs W (cipherFields k e x B Z bit)) (C*(2*w+2*w)) :=
    ShiftWords.table hu hv hq hw _ _ _ _ _ _ _ (cipher k bit)
  refine (hk.parallel ((hc false).parallel (hc true))).series (.wires ?_)
  rintro _ ⟨f,hf,rfl⟩
  rcases hf with ⟨a,ha,rfl⟩ | ⟨⟨bit,i,j⟩,h,rfl⟩
  · exact Or.inl (key_wire k e x B z Z a ha)
  have hh := cipher_wire k e x B z Z bit i j h
  cases bit
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr hh)

theorem compile (hz : Sparse (keyOffset k z))
    {n : ℕ} {f : Input → Bool} (hf : Builds (PublicChallenge.inputs k) {f} n) :
    Builds SG {f ∘ showPair k e x B z Z} (cost k w + n) := by
  simpa only [pull, Set.image_singleton] using!
    (prepare k hu hv hq hw e x B z Z hz).series (hf.subst (showPair k e x B z Z))

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseShift
