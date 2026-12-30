import FormalProof4FHE.LWE.GSWOneCircularPublicChallengeSecurity
import FormalProof4FHE.LWE.GSWOneCircularPublicCircuitInputs
import FormalProof4FHE.LWE.GSWOneCircularSharedAdderCircuit

/-! # Direct compilation of the stored view and the public challenge -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ThinBatch
open OracleComp Matrix
open scoped FormalProof4FHE
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWAccumulator GSWMasking GSWPublicKey
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Finset
open NativeBlock (install)
open Restriction (Masks)
open PublicChallenge (levels candidates entry)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "view" => StoredParity.Circuit.View k
local notation "R" => ZMod (modulus k)
local notation "M" => count k
variable {d : ℕ}
local notation "L" => BatchTranscript (ZMod (modulus k)) d (count k)
local notation "SG" => batch (modulus k) d (count k) (width k)
local notation "Inner" => Option (Fin d)
local notation "Raw" => Option (Fin (dimension k))
local notation "Sample" => Fin (count k)
local notation "Layout" => (Fin d ⊕ Fin (dimension k-d) ≃ Fin (dimension k))
local notation "q" => modulus k
local notation "S" => StoredParity.Circuit.wires k
local notation "Arith" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires
local notation "PCol" => Fin (publicSamples k)
local notation "Col" => Fin ((dimension k+1) * (levels k))
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "Row" => Fin (dimension k+1)
local notation "Pos" => Bool × Fin (dimension k+1) × Fin ((dimension k+1) * (levels k))
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
variable (e : Fin d ⊕ Fin (dimension k-d) ≃ Fin (dimension k)) (b : Bits (dimension k-d))
  (B : Masks (modulus k) (dimension k-d) (count k)) (z : HelperEntropy.Observation k)

/-! ## The variable part of a row after installing a small table -/

/-- A coordinate of a batch, with the response indexed by none. -/
def atRow {n : ℕ} (i : Option (Fin n)) (j : Sample) (X : BatchTranscript R n M) : R :=
  match i with
  | none => X.2 j
  | some a => X.1 a j

/-- Fixed exterior rows have no input. Each other row draws its
variable term from the smaller LWE table. -/
def source (e : Layout) (i : Raw) : Option (Inner) :=
  match i with
  | none => some none
  | some a => match e.symm a with
    | .inl u => some (some u)
    | .inr _ => none

def variablePart (u : Option (Inner)) (j : Sample) (X : L) : R :=
  match u with
  | none => 0
  | some i => atRow k i j X

theorem free (u : Option (Inner)) (j : Sample) : Has SG W (variablePart k u j) 0 := by
  rcases u with _|(_|i)
  · exact constant _
  · exact input.body j
  · exact input.mask i j

def save (X : L) : view := storeTranscript g (n := N) (p := pub) (install k e b B X + z)

theorem split_row (i : Raw) (j : Sample) (X : L) :
    atRow k i j (install k e b B X + z) =
      variablePart k (source k e i) j X + atRow k i j (install k e b B (0 : L) + z) := by
  cases i with
  | none =>
    change (X.2 j + _ + z.2 j) = X.2 j + (0 + _ + z.2 j)
    rw [zero_add,add_assoc]
  | some i =>
    change Sum.elim X.1 B (e.symm i) j + z.1 i j =
      variablePart k (source k e (some i)) j X +
        (Sum.elim (0 : Matrix (Fin d) (Fin M) R) B (e.symm i) j + z.1 i j)
    cases h : e.symm i <;> simp [source,h,variablePart,atRow,Sum.elim]

/-! ## Paying only for stored bits that are read -/

theorem shifted {X : Type} {U : Signals X} {f : X → R} (hf : Has U W f 0)
    (a : R) (l : Fin W) :
    Builds U {fun x ↦ (word W (f x+a)).getLsbD l.val} W := by
  have hq : q = 2^W := by unfold modulus; rfl
  have h := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.add
    («S» := Arith W f) hq f a
    (fun i hi ↦ Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single ⟨⟨i,hi⟩,rfl⟩) l
  simpa only [zero_add] using hf.series h

def localCost (n : ℕ) := (n+1)*W+n

theorem key_bit (v : view → Bool) (hv : v ∈ S) :
    Builds SG {v ∘ save k e b B z} W := by
  obtain ⟨_,⟨⟨i,j,l⟩,rfl⟩,rfl⟩ := hv
  have h := shifted k (free k (source k e i) j) (atRow k i j (install k e b B 0 + z)) l
  simp only [← split_row] at h
  simp only [Function.comp_def,save,readView_storeTranscript]
  cases i <;> exact h

theorem stored_cost {n : ℕ} {f : view → Bool} (hf : Builds S {f} n) :
    Builds SG {f ∘ save k e b B z} (localCost k n) := by
  refine PublicCircuit.recompile (hf.subst (save k e b B z)) ?_ (Set.mem_image_of_mem _ rfl)
  rintro _ ⟨v,hv,rfl⟩
  exact key_bit k e b B z v hv

/-! ## Sharing subset sums across challenges and public rows -/

def subtotal (t : Tape) (u : Option (Inner)) (c : Col) (X : L) : R :=
  ∑ j : PCol, if t c j then variablePart k u (publicColumn g (n := N) j) X else 0

theorem subtotal_cost (t : Tape) (u : Option (Inner)) (c : Col) :
    Has SG W (subtotal k t u c) (pub * (5*W)) := by
  let v (j : PCol) (X : L) : R :=
    if t c j then variablePart k u (publicColumn g (n := N) j) X else 0
  have hv (j : PCol) : Has SG W (v j) 0 := by
    by_cases h : t c j
    · simpa only [v,h,ite_true] using free k u (publicColumn g (n := N) j)
    simpa [v,h] using (constant («S» := SG) (w := W) (0 : R))
  have hq : q = 2^W := by unfold modulus; rfl
  simpa only [card_univ,Fintype.card_fin,zero_add] using!
    SharedAdder.sum hq v hv univ

/-- Both choices of message can use the same public subset sums.
Only the inner rows and the response need gates. -/
def prepared (d : ℕ) (t : Tape) :=
  batch q d M W ∪ {f | ∃ i : Option (Fin d) × Col,
    f ∈ Arith W (subtotal k t (some i.1) i.2)}

def publicCost (d : ℕ) := (d+1) * ((N+1)*W) * (pub * (5*W))

theorem prepare (t : Tape) : Builds SG (prepared k d t) (publicCost k d) := by
  let V (i : Inner × Col) := Arith W (subtotal k t (some i.1) i.2)
  have hh := PublicChallenge.parallel V (fun i ↦ subtotal_cost k t (some i.1) i.2)
  have hc : Fintype.card (Inner × Col) = (d+1) * ((N+1)*W) := by
    simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
    rfl
  rw [hc] at hh
  simpa only [zero_add] using! (Builds.wires (Set.Subset.refl SG)).parallel hh

theorem available (t : Tape) (u : Option (Inner)) (c : Col) :
    Has (prepared k d t) W (subtotal k t u c) 0 := by
  cases u with
  | none =>
    have zero : subtotal k t (d := d) none c = fun _ ↦ 0 := by
      funext X
      simp [subtotal,variablePart]
    rw [zero]
    exact constant _
  | some u => exact .wires fun _ hf ↦ Or.inr ⟨(u,c),hf⟩

/-! ## Exact encrypted words, including the challenge message -/

theorem table_row (i : Row) (j : PCol) (X : L) :
    tableOfPublicKey (save k e b B z X).1 j i =
      variablePart k (source k e (Fin.cases none some i)) (publicColumn g (n := N) j) X +
      tableOfPublicKey (save k e b B z 0).1 j i := by
  have h := split_row k e b B z (Fin.cases none some i) (publicColumn g (n := N) j) X
  simp only [tableOfPublicKey,save,storeTranscript,publicKeyView_storePublicKey,
    GSWOperations.ciphertextMatrix]
  cases i using Fin.cases <;> exact h

theorem hash (t : Tape) (i : Row) (c : Col) (X : L) :
    hashCore (tableOfPublicKey (save k e b B z X).1) t c i =
      subtotal k t (source k e (Fin.cases none some i)) c X +
      hashCore (tableOfPublicKey (save k e b B z 0).1) t c i := by
  simp only [hashCore,subsetHash,LeftoverHash.binarySubsetSum,Finset.sum_apply,subtotal,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases h : t c j
  · simp
  · simpa [h] using table_row k e b B z i j X

theorem ciphertext (t : Tape) (i : Pos) (X : L) :
    entry k i (candidates k t (save k e b B z X)) =
      subtotal k t (source k e (Fin.cases none some i.2.1)) i.2.2 X +
      entry k i (candidates k t (save k e b B z 0)) := by
  simp only [entry,candidates,ciphertextFromCore,ciphertextView_storeCiphertext,
    Matrix.add_apply,Matrix.of_apply]
  rw [hash k e b B z t i.2.1 i.2.2 X,add_assoc]

/-! ## Compiling a challenge test directly on the small table -/

def totalCost (d n : ℕ) := publicCost k d + localCost k n

theorem input_cost (t : Tape) (v : Input → Bool) (hv : v ∈ PublicChallenge.inputs k) :
    Builds (prepared k d t) {v ∘ candidates k t ∘ save k e b B z} W := by
  rcases hv with ⟨u,hu,rfl⟩ | ⟨i,l,rfl⟩
  · have h := key_bit k e b B z u hu
    have hw : Builds (prepared k d t) SG 0 := .wires (fun _ hg ↦ Or.inl hg)
    simpa only [zero_add] using! hw.series h
  have h := shifted k (available k t (source k e (Fin.cases none some i.2.1)) i.2.2)
    (entry k i (candidates k t (save k e b B z 0))) l
  simp only [Function.comp_def]
  simp only [← ciphertext] at h
  exact h

/-- First build the shared, variable subset sums. The restricted test
needs at most n+1 input bits, each obtained with one fixed offset. -/
theorem challenge_cost (t : Tape) {n : ℕ} {f : Input → Bool} (hf : Builds (PublicChallenge.inputs k) {f} n) :
    Builds SG {(f ∘ candidates k t) ∘ save k e b B z} (totalCost k d n) := by
  refine (prepare k t).series ?_
  refine PublicCircuit.recompile (hf.subst (candidates k t ∘ save k e b B z)) ?_
    (Set.mem_image_of_mem _ rfl)
  rintro _ ⟨v,hv,rfl⟩
  exact input_cost k e b B z t v hv

end

end FormalProof4FHE.LWE.GSWOneCircular.ThinBatch
