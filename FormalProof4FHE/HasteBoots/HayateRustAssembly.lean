module
public import FormalProof4FHE.HasteBoots.HayateRustProductCalls
public import FormalProof4FHE.HasteBoots.HayateRustRoleOpening

@[expose] public section
/-!
# Data supplied to the opening stage builders

The returns of product verification and lookup verification meet
the evaluations in the submitted proof. Each result is handed to
the schedule check in the same invocation.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAssembly

open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain HayateRustSource
open HayateRustEntry (Entry)
open HayateRustRoles (singleGate)
open HayateRustDeferred (path)
open HayateRustSchedule (extension)
open HayateRustVerifiers

set_option maxHeartbeats 3200000
set_option maxRecDepth 26000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {x y z : S}

variable {c : Call α}

open HayateRustRoleOpening (stageId)
open HayateRustProductCalls (answerId productProof degree)
open HayateRustDirect (rotStage keyStage)

abbrev assemble := "snarks::virtual_schedule::assemble"

structure Batch (b : Bool) (k : Entry) (a c : Call α) (r : Local α) : Prop where
  gatesEq : c.arg 0 = .word (gates b k a)
  key : c.arg 1 = .flag (!b)
  digits : c.arg 2 = degree b k r
  first : c.arg 3 = .word (((degree b k r).num + (if b && !HayateRustRoleOpening.prefixed k then 2 else 1)) % 2^64)
  borrows : c.arg 4 = .word (((comparisons b a).get 0).get 0).len
  ring : c.arg 5 = ((setup b a).get 0).get 0
  product : c.arg 6 = r (answerId b k)
  coeffs : c.arg 7 = (productProof b a).get 2
  keys : c.arg 8 = (productProof b a).get 1
  query : c.arg 9 = r (compareId b k)
  values : c.arg 10 = (comparisons b a).get 2
  initial : b = false → c.arg 11 = r 22
  extracted : b = false → c.arg 12 = r 23
  rotated : b = true → k = .batch → c.arg 12 = r 22
  prefixed : b = true → k = .general17 → c.arg 12 = r 34
  checked : r (stageId b k) = c.out

theorem batch (many : singleGate k = false)
    (run : Chain (At m fx b k a r t) (beforeOpening b k) x y) :
    ∃ u v c, Batch b k a c r ∧ Run library m fx (.foreign assemble) c u v := by
  have seen : Present (stageId b k) (beforeOpening b k) := by
    cases b <;> cases k <;> first
      | (solve | cases many)
      | simp [Present,beforeOpening,path,stageId,offset,singleGate]
  obtain ⟨u,v,c,_,⟨out,_,cs⟩,pass⟩ := from_path run seen
  refine ⟨u,v,c,?_,?_⟩
  · cases b <;> cases k <;> first
      | (solve | cases many)
      | exact ⟨cs.1,cs.2.1,cs.2.2.1,cs.2.2.2.1,cs.2.2.2.2.1,cs.2.2.2.2.2.1,
          cs.2.2.2.2.2.2.1,cs.2.2.2.2.2.2.2.1,cs.2.2.2.2.2.2.2.2.1,
          cs.2.2.2.2.2.2.2.2.2.1,cs.2.2.2.2.2.2.2.2.2.2.1,
          by first | exact fun _ => cs.2.2.2.2.2.2.2.2.2.2.2.1 | simp,
          by first | exact fun _ => cs.2.2.2.2.2.2.2.2.2.2.2.2.1 | simp,
          by first | exact fun _ _ => cs.2.2.2.2.2.2.2.2.2.2.2.1 | solve | simp,
          by first | exact fun _ _ => cs.2.2.2.2.2.2.2.2.2.2.2.1 | solve | simp,out⟩
  · cases b <;> cases k <;> first | exact pass | cases many
abbrev builder (b : Bool) := if b then rotStage else keyStage

structure Direct (b : Bool) (a c : Call α) (r : Local α) : Prop where
  digits : c.arg 0 = r (countId b .direct16)
  width : b = true → c.arg 1 = ((params b a).get 0).get 1
  ring : c.arg (if b then 2 else 1) = ((setup b a).get 0).get 0
  borrows : c.arg (if b then 3 else 2) = .word ((comparisons b a).get 0).len
  product : c.arg (if b then 5 else 4) = r (if b then 13 else 9)
  lookup : c.arg (if b then 6 else 5) = r (compareId b .direct16)
  accumulator : b = true → c.arg 7 = r 15
  monomial : b = true → c.arg 8 = r 16
  initial : b = false → c.arg 3 = r 22
  extracted : b = false → c.arg 6 = r 23
  checked : r (stageId b .direct16) = c.out

theorem direct (run : Chain (At m fx b .direct16 a r t) (beforeOpening b .direct16) x y) :
    ∃ u v c, Direct b a c r ∧ Run library m fx (.foreign (builder b)) c u v := by
  have seen : Present (stageId b .direct16) (beforeOpening b .direct16) := by
    cases b <;> simp [Present,beforeOpening,path,stageId,offset,singleGate]
  obtain ⟨u,v,c,_,⟨out,_,cs⟩,pass⟩ := from_path run seen
  refine ⟨u,v,c,?_,?_⟩
  · cases b
    · exact ⟨cs.1,by simp,cs.2.1,cs.2.2.1,cs.2.2.2.2.1,cs.2.2.2.2.2.1,by simp,by simp,
      fun _ => cs.2.2.2.1,fun _ => cs.2.2.2.2.2.2.1,out⟩
    exact ⟨cs.1,fun _ => cs.2.1,cs.2.2.1,cs.2.2.2.1,cs.2.2.2.2.1,cs.2.2.2.2.2.1,
      fun _ => cs.2.2.2.2.2.2.1,fun _ => cs.2.2.2.2.2.2.2.1,by simp,by simp,out⟩
  · cases b <;> exact pass
open HayateRustRoleOpening (rootResult)

abbrev directRoots := "snarks::virtual_schedule::direct_roots"
abbrev batchRoots := "snarks::virtual_schedule::batch_roots"

def keyListId (b : Bool) (k : Entry) := offset b k (12,6,7) (8,2)

def coeffRoots (b : Bool) (k : Entry) (a : Call α) :=
  (packet b a).get (if b then if HayateRustRoleOpening.prefixed k then 2 else 1 else 0)

def accumulators (b : Bool) (k : Entry) (a : Call α) : Value α :=
  if b && !HayateRustRoleOpening.prefixed k then .variant 1 [(packet b a).get 2]
  else .variant 0 []

structure Lists (b : Bool) (k : Entry) (a c : Call α) (r : Local α) : Prop where
  count : singleGate k = false → c.arg 0 = .word (gates b k a)
  coeffs : c.arg (if singleGate k then 0 else 2) = coeffRoots b k a
  borrows : c.arg (if singleGate k then 3 else 4) = (comparisons b a).get 0
  acc : c.arg (if singleGate k then 1 else 3) = accumulators b k a
  keys : c.arg (if singleGate k then 2 else 5) = r (keyListId b k)
  output : r (rootResult b k) = c.out

theorem lists (run : Chain (At m fx b k a r t) (beforeOpening b k) x y) :
    ∃ u v c, Lists b k a c r ∧ Run library m fx
      (.foreign (if singleGate k then directRoots else batchRoots)) c u v := by
  have seen : Present (rootResult b k) (beforeOpening b k) := by
    cases b <;> cases k <;> simp [Present,beforeOpening,path,rootResult,offset,singleGate]
  obtain ⟨u,v,c,_,⟨out,_,cs⟩,pass⟩ := from_path run seen
  refine ⟨u,v,c,?_,?_⟩
  · cases b <;> cases k <;> first
      | exact ⟨by simp [singleGate],cs.1,cs.2.2.2.1,cs.2.1,cs.2.2.1,out⟩
      | exact ⟨fun _ => cs.1,cs.2.2.1,cs.2.2.2.2.1,cs.2.2.2.1,cs.2.2.2.2.2.1,out⟩
  · cases b <;> cases k <;> exact pass
abbrev flow := "snarks::packed_key_switch::canonical::protocol::"
abbrev queryValues := flow ++ "query_values"
abbrev keyInputs := flow ++ "key_inputs"
abbrev keyOutputs := flow ++ "key_outputs"
abbrev rotationTail := "snarks::packed_pbs::canonical::rotation_tail"

theorem key_inputs (run : Chain (At m fx false k a r t) (beforeOpening false k) x y) :
    ∃ u v c, r 22 = c.out ∧ c.arg (if singleGate k then 0 else 2) = r 6 ∧
      c.arg (if singleGate k then 1 else 3) = (packet false a).get 1 ∧
      Run library m fx (.foreign (if singleGate k then queryValues else keyInputs)) c u v := by
  have seen : Present 22 (beforeOpening false k) := by cases k <;> simp [Present,beforeOpening,path]
  obtain ⟨u,v,c,_,⟨out,_,cs⟩,pass⟩ := from_path run seen
  refine ⟨u,v,c,by cases k <;> exact out,?_⟩
  cases k <;> first
    | exact ⟨cs.1,cs.2.1,pass⟩
    | exact ⟨cs.2.2.1,cs.2.2.2.1,pass⟩

theorem key_outputs (run : Chain (At m fx false k a r t) (beforeOpening false k) x y) :
    ∃ u v c, r 23 = c.out ∧
      c.arg (if singleGate k then 0 else 2) = (if singleGate k then (r 11).get 0 else r 14) ∧
      c.arg (if singleGate k then 1 else 3) =
        (if singleGate k then ((packet false a).get 4).get 1 else (packet false a).get 4) ∧
      Run library m fx (.foreign (if singleGate k then queryValues else keyOutputs)) c u v := by
  have seen : Present 23 (beforeOpening false k) := by cases k <;> simp [Present,beforeOpening,path]
  obtain ⟨u,v,c,_,⟨out,_,cs⟩,pass⟩ := from_path run seen
  refine ⟨u,v,c,by cases k <;> exact out,?_⟩
  cases k <;> first
    | exact ⟨cs.1,cs.2.1,pass⟩
    | exact ⟨cs.2.2.1,cs.2.2.2.1,pass⟩

theorem rotation_tail (run : Chain (At m fx true .batch a r t) (beforeOpening true .batch) x y) :
    ∃ u v c, r 22 = c.out ∧ c.arg 2 = ((setup true a).get 0).get 0 ∧
      c.arg 4 = .flag ((((params true a).get 0).get 7).tag == 1) ∧ c.arg 5 = r 12 ∧
      Run library m fx (.foreign rotationTail) c u v := by
  have seen : Present 22 (beforeOpening true .batch) := by simp [Present,beforeOpening,path]
  obtain ⟨u,v,c,_,⟨out,_,cs⟩,pass⟩ := from_path run seen
  exact ⟨u,v,c,out,cs.2.2.1,cs.2.2.2.2.1,cs.2.2.2.2.2.1,pass⟩
abbrev checkFlow := flow ++ "checked::"
abbrev makeEndpoint := checkFlow ++ "endpoint"
abbrev makeBatch := checkFlow ++ "batch"
abbrev checkOne := checkFlow ++ "known"
abbrev checkBatch := checkFlow ++ "all_known"

theorem endpoints (run : Chain (At m fx false k a r t) (head false k) x y) :
    ∃ u v c, r 24 = c.out ∧ c.arg 0 = a.arg 1 ∧ c.arg 1 = (a.arg 2).get 0 ∧
      c.arg 2 = a.arg 3 ∧ c.arg 3 = a.arg 4 ∧ c.arg 4 = a.arg 5 ∧
      Run library m fx (.foreign (if singleGate k then makeEndpoint else makeBatch)) c u v := by
  have seen : Present 24 (head false k) := by cases k <;> simp [Present,head,path]
  obtain ⟨u,v,c,_,⟨out,_,cs⟩,pass⟩ := from_path run seen
  refine ⟨u,v,c,?_⟩
  cases k <;> exact ⟨out,cs.1,cs.2.1,cs.2.2.1,cs.2.2.2.1,cs.2.2.2.2.1,pass⟩

theorem check_inputs (run : Chain (At m fx false k a r t) (head false k) x y) :
    ∃ u v c, c.arg 0 = (a.arg 1).get 3 ∧ c.arg 1 = ((a.arg 2).get 0).get 2 ∧
      c.arg 2 = (r 24).get 3 ∧ c.arg 3 = r 6 ∧ c.arg 4 = (a.arg 6).get 1 ∧
      Run library m fx (.foreign (if singleGate k then checkOne else checkBatch)) c u v := by
  have seen : Present 25 (head false k) := by cases k <;> simp [Present,head,path]
  obtain ⟨u,v,c,_,⟨_,_,cs⟩,pass⟩ := from_path run seen
  refine ⟨u,v,c,?_⟩
  cases k <;> exact ⟨cs.1,cs.2.1,cs.2.2.1,cs.2.2.2.1,cs.2.2.2.2.1,pass⟩
abbrev statement := "snarks::packed_pbs::canonical::statement"
abbrev borrowed := "snarks::packed_pbs::canonical::impl::borrowed"
abbrev generalStatement := "snarks::packed_pbs::canonical::normalize_general_statement"
abbrev collecting := "snarks::packed_pbs::canonical::handoff::collect_statements"
abbrev outputs := "snarks::packed_pbs::canonical::handoff::batch_outputs"
abbrev generalOutputs := "snarks::packed_pbs::canonical::handoff::prefix_outputs"

def normalizedId (k : Entry) := offset true k (7,23,29) (0,0)
def columnsId (k : Entry) := offset true k (8,24,30) (0,0)

theorem statement_call (pre : Chain (At m fx true .direct16 a r t)
    (head true .direct16) x y) :
    ∃ u v c, c.arg 0 = (a.arg 0).get 0 ∧ c.arg 1 = a.arg 2 ∧ r 7 = c.out ∧
      Run library m fx (.foreign statement) c u v := by
  have seen : Present 7 (head true .direct16) := by simp [Present,head,path]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path pre seen
  exact ⟨u,v,c,args.1,args.2.1,out,run⟩

theorem borrowed_call (pre : Chain (At m fx true .direct16 a r t)
    (head true .direct16) x y) :
    ∃ u v c, c.arg 0 = r 7 ∧ r 8 = c.out ∧ Run library m fx (.foreign borrowed) c u v := by
  have seen : Present 8 (head true .direct16) := by simp [Present,head,path]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path pre seen
  exact ⟨u,v,c,args.1,out,run⟩

theorem collect_call (many : singleGate k = false)
    (pre : Chain (At m fx true k a r t) (head true k) x y) :
    ∃ u v c, c.arg 0 = (a.arg 0).get 0 ∧ c.arg 1 = a.arg 2 ∧
      c.arg 2 = m.named (if HayateRustRoleOpening.prefixed k then generalStatement else statement) ∧
      r (normalizedId k) = c.out ∧ Run library m fx (.foreign collecting) c u v := by
  have seen : Present (normalizedId k) (head true k) := by
    cases k <;> first | (solve | cases many) | simp [Present,head,path,normalizedId,offset]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path pre seen
  refine ⟨u,v,c,?_⟩
  cases k <;> first | (solve | cases many) | exact ⟨args.1,args.2.1,args.2.2.1,out,run⟩

theorem columns_call (many : singleGate k = false)
    (post : Chain (At m fx true k a r t) (beforeOpening true k) x y) :
    ∃ u v c, c.arg 0 = r (normalizedId k) ∧ r (columnsId k) = c.out ∧
      Run library m fx (.foreign (if HayateRustRoleOpening.prefixed k then generalOutputs
        else outputs)) c u v := by
  have seen : Present (columnsId k) (beforeOpening true k) := by
    cases k <;> first | (solve | cases many) | simp [Present,beforeOpening,path,columnsId,offset]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path post seen
  refine ⟨u,v,c,?_⟩
  cases k <;> first | (solve | cases many) | exact ⟨args.1,out,run⟩
abbrev fusedInputs := "snarks::packed_pbs::public_inputs"
abbrev prefixInputs := "snarks::packed_pbs::canonical::prefix_inputs"
abbrev accShape := "snarks::packed_accumulator::impl::new"
abbrev radixValue := "snarks::packed_decomposition::impl::radix"
abbrev encodedBase := "snarks::packed_pbs::canonical::usize_to_field_pbs"

def shapeId (k : Entry) := offset true k (27,25,31) (0,0)
def basisId (k : Entry) := offset true k (28,26,32) (0,0)
def baseId (k : Entry) := offset true k (29,27,33) (0,0)

theorem direct_inputs (pre : Chain (At m fx true .direct16 a r t)
    (head true .direct16) x y) :
    ∃ u v c, c.arg 0 = (a.arg 1).get 0 ∧ c.arg 1 = r 8 ∧ r 9 = c.out ∧
      Run library m fx (.foreign fusedInputs) c u v := by
  have seen : Present 9 (head true .direct16) := by simp [Present,head,path]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path pre seen
  exact ⟨u,v,c,args.1,args.2.1,out,run⟩

theorem prefix_inputs (pre : Chain (At m fx true .general17 a r t)
    (head true .general17) x y) :
    ∃ u v c, c.arg 0 = (a.arg 1).get 0 ∧ c.arg 1 = r 29 ∧ r 5 = c.out ∧
      Run library m fx (.foreign prefixInputs) c u v := by
  have seen : Present 5 (head true .general17) := by simp [Present,head,path]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path pre seen
  exact ⟨u,v,c,args.1,args.2.1,out,run⟩

theorem shape_inputs {y' : S} (pre : Chain (At m fx true k a r t) (head true k) x y)
    (post : Chain (At m fx true k a r t) (beforeOpening true k) y' z) :
    ∃ u v c, c.arg 0 = ((a.arg 1).get 0).get 0 ∧ c.arg 1 = ((a.arg 1).get 0).get 1 ∧
      r (shapeId k) = c.out ∧ Run library m fx (.foreign accShape) c u v := by
  cases k
  · have seen : Present 27 (beforeOpening true .direct16) := by simp [Present,beforeOpening,path]
    obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path post seen
    exact ⟨u,v,c,args.1,args.2.1,out,run⟩
  · have seen : Present 25 (beforeOpening true .batch) := by simp [Present,beforeOpening,path]
    obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path post seen
    exact ⟨u,v,c,args.1,args.2.1,out,run⟩
  have seen : Present 31 (head true .general17) := by simp [Present,head,path]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path pre seen
  exact ⟨u,v,c,args.1,args.2.1,out,run⟩

theorem radix_inputs (pre : Chain (At m fx true k a r t) (head true k) x y) :
    ∃ u v c, c.arg 0 = r (configId true k) ∧ r (basisId k) = c.out ∧
      Run library m fx (.foreign radixValue) c u v := by
  have seen : Present (basisId k) (head true k) := by cases k <;> simp [Present,head,path,basisId,offset]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path pre seen
  refine ⟨u,v,c,?_⟩
  cases k <;> exact ⟨args.1,out,run⟩

theorem encode_inputs (pre : Chain (At m fx true k a r t) (head true k) x y) :
    ∃ u v c, c.arg 0 = r (basisId k) ∧ r (baseId k) = c.out ∧
      Run library m fx (.foreign encodedBase) c u v := by
  have seen : Present (baseId k) (head true k) := by cases k <;> simp [Present,head,path,baseId,offset]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path pre seen
  refine ⟨u,v,c,?_⟩
  cases k <;> exact ⟨args.1,out,run⟩
abbrev lastClaim := "snarks::packed_pbs::canonical::prefix_checks::final_answers"
abbrev prefixRows := "snarks::packed_pbs::canonical::prefix_checks::stages"

theorem final_answers
    (run : Chain (At m fx true .general17 a r t) (beforeOpening true .general17) x y) :
    ∃ u v c, Run library m fx (.foreign lastClaim) c u v ∧
      c.arg 0 = r 31 ∧ c.arg 1 = (params true a).get 0 ∧ c.arg 2 = (r 5).get 1 ∧
      c.arg 3 = (packet true a).get 3 ∧ c.arg 4 = r 14 ∧ c.arg 5 = r 15 ∧ r 16 = c.out := by
  obtain ⟨u,v,c,_,⟨out,_,cs⟩,pass⟩ := from_path (i := 16) run
    (by simp [Present,beforeOpening,path])
  exact ⟨u,v,c,pass,cs.1,cs.2.1,cs.2.2.1,cs.2.2.2.1,cs.2.2.2.2.1,cs.2.2.2.2.2.1,out⟩

theorem prefix_stages
    (run : Chain (At m fx true .general17 a r t) (beforeOpening true .general17) x y) :
    ∃ u v c, Run library m fx (.foreign prefixRows) c u v ∧
      c.arg 0 = ((setup true a).get 0).get 0 ∧ c.arg 1 = r 26 ∧
      c.arg 3 = r 13 ∧ c.arg 4 = ((packet true a).get 6).get 1 ∧
      c.arg 5 = ((packet true a).get 6).get 2 ∧ c.arg 6 = ((packet true a).get 6).get 3 ∧
      c.arg 7 = r 16 ∧ r 34 = c.out := by
  obtain ⟨u,v,c,_,⟨out,_,cs⟩,pass⟩ := from_path (i := 34) run
    (by simp [Present,beforeOpening,path])
  exact ⟨u,v,c,pass,cs.1,cs.2.1,cs.2.2.2.1,cs.2.2.2.2.1,cs.2.2.2.2.2.1,
    cs.2.2.2.2.2.2.1,cs.2.2.2.2.2.2.2.1,out⟩
end FormalProof4FHE.HasteBoots.HayateRustAssembly
