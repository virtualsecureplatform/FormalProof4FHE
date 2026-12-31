module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSimulation

@[expose] public section
/-! Resolve the inputs to the commitment builders. Every coefficient, accumulator and borrow list comes from the submitted role packet, and each key array comes from the same caller's public key. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain
open HayateRustEntry HayateRustAccepted
open HayateRustDeferred (path)
open HayateRustRoles (singleGate handoffId keyId keySlot mainSlot)
open HayateRustVerifiers (role params setup packet gates opening comparisons head beforeOpening
  finish offset configId countId compareId checkId openId program Present from_path)

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {s : Surface} {x y z : S}
open Values (elements)
variable {f : Span α S}

namespace Roster

abbrev directCall := "snarks::virtual_schedule::direct_roots"
abbrev batchCall := "snarks::virtual_schedule::batch_roots"

def unwrap : Value α → List (Value α)
  | .variant 1 xs => xs
  | _ => []

def commitments (os : Value α) := (elements os).map (·.get 1)

def gate (cs accumulators bs : Value α) (g : ℕ) : List (Value α) :=
  elements (cs.get g) ++ ((elements (accumulators.get 0))[g]?).toList ++ elements (bs.get g)

def direct (cs acc cols br : Value α) :=
  Value.fields (elements cs ++ unwrap acc ++ commitments cols ++ elements br)

def batch (n : ℕ) (cs acc br cols : Value α) :=
  Value.fields ((List.range n).flatMap (gate cs acc br) ++ commitments cols)

structure Methods (m : Model α) : Prop where
  columns : ∀ c, m.primitive keyColumns c → commitments c.out = elements (c.arg 1)
  single : ∀ c, m.primitive directCall c →
    c.out = direct (c.arg 0) (c.arg 1) (c.arg 2) (c.arg 3)
  multiple : ∀ c, m.primitive batchCall c →
    c.out = batch (c.arg 0).num (c.arg 2) (c.arg 3) (c.arg 4) (c.arg 5)

def position (b : Bool) (k : Entry) := offset b k (12,6,7) (8,2)
def keyList (b : Bool) (a : Call α) :=
  (if b then (setup b a).get 1 else setup b a).get (if b then 0 else 2)
def coeff (b : Bool) (k : Entry) (a : Call α) :=
  (packet b a).get (if b then if prefixed k then 2 else 1 else 0)
def acc (b : Bool) (k : Entry) (a : Call α) : Value α :=
  if b && !prefixed k then .variant 1 [(packet b a).get 2] else .variant 0 []
def br (b : Bool) (a : Call α) := (comparisons b a).get 0

def input (b : Bool) (k : Entry) (a : Call α) (n : ℕ) : Value α :=
  let keys := elements (keyList b a)
  let cs := coeff b k a
  let as' := acc b k a
  let bs := br b a
  if singleGate k then .fields (elements cs ++ unwrap as' ++ keys ++ elements bs)
  else .fields ((List.range n).flatMap (gate cs as' bs) ++ keys)

variable (ok : f.Valid m fx b k)
include ok

theorem key_call :
    ∃ c, m.primitive keyColumns c ∧ c.arg 1 = keyList b f.call ∧
      f.values (position b k) = c.out := by
  have seen : Present (position b k) (head b k) := by
    cases b <;> cases k <;> simp [Present,head,path,position,offset,singleGate]
  obtain ⟨_,_,c,_,⟨out,_,args⟩,run⟩ := from_path ok.first seen
  have call : Returns library m (.body (oracleId b)) c := by
    cases b <;> cases k <;> exact run.returns
  obtain ⟨d,p,_,key,ret⟩ := column_source (b := b) call
  refine ⟨d,p,?_,?_⟩
  · cases b
    · cases k <;> exact key.trans (congrArg (·.get 2) args.2.1)
    cases k <;> exact key.trans (congrArg (·.get 0) args.2.1)
  cases b <;> cases k <;> exact Eq.trans out ret

theorem key_eq (methods : Methods m) :
    commitments (f.values (position b k)) = elements (keyList b f.call) := by
  obtain ⟨_,call,keys,h⟩ := key_call ok
  rw [h,methods.columns _ call,keys]

theorem result (methods : Methods m) :
    f.checked.arg 9 = input b k f.call (gates b k f.call) := by
  have seen : Present (rootResult b k) (preparation b k) := by
    cases b <;> cases k <;> simp [Present,preparation,beforeOpening,rootResult,offset,singleGate,path,List.dropLast]
  obtain ⟨_,_,c,_,⟨out,_,args⟩,run⟩ := from_path ok.stages seen
  have ret : f.values (rootResult b k) = c.out := by
    cases b <;> cases k <;> exact out
  rw [ok.fields.listed,ret]
  have cols := key_eq ok methods
  cases b <;> cases k
  all_goals
    first
    | have call : m.primitive directCall c := run.returns.primitive_call
      rw [methods.single _ call,direct,args.1,args.2.1,args.2.2.1,args.2.2.2.1]
      erw [cols]
      rfl
    | have call : m.primitive batchCall c := run.returns.primitive_call
      rw [methods.multiple _ call,batch,args.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,
        args.2.2.2.2.2.1]
      erw [cols]
      rfl

end Roster

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
