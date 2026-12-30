module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeDraw
public import FormalProof4FHE.HasteBoots.HayateSwitchTapeWords
public import FormalProof4FHE.HasteBoots.HayateSwitchStream

@[expose] public section
/-! Execute the XOF word closure and the Goldilocks filter on each
eight-byte block. The derived list agrees with the rejection sampler
for every prefix, including exhausted prefixes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Sampling
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)
open HayateTape (Word)
open NativeAtomicIndexLaw (blocks)
open CanonicalByteMask (decode)
variable {m n : ℕ}


inductive Data where
  | reader
  | block (w : Word)
  | iter
  | base (x : Goldilocks)
  | scalar (x : K)
  | key (k : Bytes)
  | filtered (k : Bytes)
  | mapped (k : Bytes) (n : ℕ)
  | values (xs : List K)

abbrev Val := Cell Data

def globals (id : ℕ) : Val :=
  if id = 66 then .word goldilocksModulus else Code.sexticGlobal id

def wordVM : Machine Data (List Word) :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 290,[.subptr p [0],.ptr q] =>
      match (m.slots p).field 0,m.slots q,m.state with
      | .custom .reader,.vector 8 _,w::ws =>
        some (.absent,{m.write q (.custom (.block w)) with state := ws})
      | _,_,_ => none
    | 291,[.custom (.block w)] =>
      some (.word (TranscriptFrame.fromLittleEndian (List.ofFn w)),m)
    | _,_ => none⟩

def word (ws : List Word) : Option (ℕ × List Word) := do
  let (.word u,rest) ← Code.eval wordVM Code.readWord 3
    (Code.external Code.readWord [Code.borrow Code.readWord,.absent]
      (.pair (.custom .reader) .empty)) ws | none
  return (u,rest)

theorem word_eq (w : Word) (ws : List Word) :
    word (w::ws) = some (decode w,ws) := by
  rw [← CanonicalTranscriptSampler.fromLittleEndian_ofFn]
  rfl

theorem word_nil : word [] = none := rfl

def select (x : ℕ) : Option Bool := do
  let .flag b ← Code.evaluate ⟨globals,fun _ _ _ => none⟩ Code.belowModulus 1
    [.absent,.pair (.word x) .empty] | none
  return b

theorem select_eq (x : ℕ) : select x = some (decide (x < goldilocksModulus)) := rfl

theorem candidate_eq (w : Word) :
    Stream.candidate w = if decode w < goldilocksModulus then
      some (decode w : Goldilocks) else none := by
  have fits : decode w < 2^64 := CanonicalByteMask.decode_lt w
  rw [Stream.candidate,NativeFieldVectorFresh.candidate,CanonicalTranscriptSampler.candidate_ofFn,
    CanonicalByteMask.masked_eq_mod,
    show CanonicalByteSampler.bits goldilocksModulus = 64 by decide,Nat.mod_eq_of_lt fits]

def scan : ℕ → List Word → Option (List ℕ)
  | 0,_ => some []
  | f+1,ws => do
    let (x,ys) ← word ws
    let b ← select x
    let zs ← scan f ys
    return if b then x::zs else zs

def castList (ys : List ℕ) : List Goldilocks := ys.map Nat.cast

theorem scan_eq (ws : List Word) :
    ∃ ys, scan ws.length ws = some ys ∧ castList ys = Stream.keep ws := by
  induction ws with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨ys,eq,kept⟩ := ih
    simp only [List.length_cons,scan,word_eq,select_eq,eq,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,decide_eq_true_eq]
    by_cases ok : decode w < goldilocksModulus
    · rw [ite_eq_left ok,Stream.cons_some (by rw [candidate_eq,ite_eq_left ok])]
      exact ⟨_,rfl,congrArg (List.cons _) kept⟩
    · rw [ite_eq_right ok,Stream.cons_none (by rw [candidate_eq,ite_eq_right ok])]
      exact ⟨_,rfl,kept⟩

end Sampling

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
