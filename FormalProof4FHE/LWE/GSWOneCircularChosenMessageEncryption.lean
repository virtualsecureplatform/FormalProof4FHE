import FormalProof4FHE.LWE.GSWOneCircularPublicCircuitSecurity

/-! # From public key bits to public GSW encryptions -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ChosenMessage

open GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Switch.Slice.Partial.Graph.Gates.Unread (Entries uses)
open DigitSlice (Observers Noises Secure)

open GSWGadget GSWAccumulator GSWMasking GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## Preprocessing the public key to form subset sums -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "view" => StoredParity.Circuit.View k

local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "rows" => Fin (dimension k + 1)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "readKey" => (fun v : view ↦ readView g (maskingView g v))

def table (v : view) : Table (modulus k) N pub := tableOfPublicKey v.1

theorem zero_row (v : view) (j : Fin pub) :
    table k v j 0 = (readKey v).2 (publicColumn g j) := by
  simp [table,readView,maskingView,publicColumn]

theorem next_row (v : view) (j : Fin pub) (i : Fin N) :
    table k v j i.succ = (readKey v).1 i (publicColumn g j) := by
  simp [table,readView,maskingView,publicColumn]

theorem table_input (j : Fin pub) (r : rows) :
    Has S W (fun v ↦ table k v j r) 0 := by
  apply Builds.wires
  rintro _ ⟨u,rfl⟩
  refine Fin.cases ?_ (fun i ↦ ?_) r
  · simp_rw [zero_row]
    exact ⟨_,⟨(none,publicColumn g j,u),rfl⟩,rfl⟩
  · simp_rw [next_row]
    exact ⟨_,⟨(some i,publicColumn g j,u),rfl⟩,rfl⟩

theorem table_visible {X Y : BatchTranscript R N (count k)}
    (h : Switch.Slice.Partial.Graph.Gates.Unread.visible g pub ∅ X Y) :
    table k (save X) = table k (save Y) := by
  funext j r
  refine Fin.cases ?_ (fun i ↦ ?_) r
  · simp only [zero_row,readView_storeTranscript,h.1]
  simp only [next_row,readView_storeTranscript]
  exact h.2 i (publicColumn g j) (by simp [Switch.tag,publicColumn])

theorem subset_size (bits : Fin pub → Bool) (r : rows) :
    Has S W (fun v ↦ subsetHash (table k v) bits r) (pub * adder W) := by
  have h (j : Fin pub) : Has S W (fun v ↦ if bits j then table k v j r else 0) 0 := by
    cases hb : bits j
    · simp only [Bool.false_eq_true,ite_false]
      exact constant 0
    · simp only [ite_true]
      exact table_input k j r
  have he (v : view) : subsetHash (table k v) bits r =
      ∑ j, if bits j then table k v j r else 0 := by
    simp only [subsetHash,LeftoverHash.binarySubsetSum,Finset.sum_apply,ite_apply,Pi.zero_apply]
  simp_rw [he]
  have hu := sum (show modulus k = 2^W by unfold modulus; rfl)
    (fun j v ↦ if bits j then table k v j r else 0) h Finset.univ
  simpa only [Finset.card_univ,Fintype.card_fin,zero_add] using hu

end

/-! ## Circuit bound for the actual stored public encryption -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "view" => StoredParity.Circuit.View k

local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "rows" => Fin (dimension k + 1)
local notation "cols" => Fin ((dimension k + 1) * width k)
local notation "Tape" => Coins (publicSamples k) ((dimension k + 1) * width k)
local notation "CT" => StoredCiphertext (native k) (dimension k + 1)

/-- Both potential inputs are functions of the same selector tape.
Only the one selected by the experiment reaches the second stage. -/
abbrev Input := StoredParity.Circuit.View k × (Bool → CT)

def prepare (c : Tape) (v : view) : Input k :=
  (v,fun m ↦ ciphertextFromCore g (hashCore (table k v) c) m)

theorem prepare_eq (c : Tape) (v : view) (m : Bool) :
    (prepare k c v).2 m = GSWPublicKey.encryptStored g v.1 (storeCoins c) m := by
  have h := encryptStored_eq_ciphertextFromCore g (table k v) c m
  rw [show storeTable (table k v) = v.1 from storeTable_tableOfPublicKey _] at h
  exact h.symm

def readBit (m : Bool) (i : rows) (j : cols) (u : Fin W) (x : Input k) : Bool :=
  (word W (ciphertextView g (x.2 m) i j)).getLsbD u.val

def inputs : Signals (Input k) :=
  pull Prod.fst S ∪ {x | ∃ m i j u, x = readBit k m i j u}

noncomputable def prepCost : Polynomial ℕ :=
  let w := (Polynomial.X+1)^2
  let p := (size+1)*w + 2*Polynomial.X + 1
  let a := w*(4*w+2)
  p*a+a

theorem prep_eval : prepCost.eval k = pub * adder W + adder W := by
  simp only [prepCost,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq]
  rfl

theorem cipher_size (c : Tape) (m : Bool) (i : rows) (j : cols) :
    Has S W (fun v ↦ ciphertextView g ((prepare k c v).2 m) i j) (prepCost.eval k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hu := plus hq (subset_size k (c j) i)
    (constant (((bitMessage m : R) • gadget g (N+1)) i j))
  simp only [prepare,ciphertextFromCore,ciphertextView_storeCiphertext,prep_eval]
  simpa only [add_zero] using! hu

theorem access (c : Tape) : pull (prepare k c) (inputs k) ⊆
    PublicCircuit.signals k (prepCost.eval k) := by
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with ⟨v,hv,rfl⟩|⟨m,i,j,u,rfl⟩
  · exact PublicCircuit.originals k _ hv
  apply PublicCircuit.local_input
  · have h := cipher_size k c m i j
    exact (h.series (single (a := readBit k m i j u ∘ prepare k c)
      (show _ ∈ _ from ⟨u,rfl⟩))).budget (by omega)
  intro X Y h
  simp only [Function.comp_apply,readBit,prepare,table_visible k h]

end

end FormalProof4FHE.LWE.GSWOneCircular.ChosenMessage
