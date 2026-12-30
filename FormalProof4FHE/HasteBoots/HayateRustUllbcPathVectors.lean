module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathCalls

@[expose] public section
/-!
# Read Vec results from the actual arguments and write to each local destination
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathVectors

open HayateRustSource (sourceBody count siteHooks)
open HayateRustUllbc (BasicBlock End Invocation Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Root Address)
open HayateRustUllbcMerkleEntry (Layout method raw Context Accept proceed tested top)
open HayateRustUllbcMerkleQueries (Validated)
open HayateRustUllbcMerkleCursor (Cursor)
open HayateRustUllbcHashState (digest Output Read)
open HayateRustUllbcFixedVisible (Visible visible)
open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcRelocate (address value push map_eq)
open HayateRustUllbcMirror (Mirror mirror enter)
open HayateRustUllbcStore (replace write store load_store)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcDriver (Handler Next Receipt block run invoke call answer)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcStack (Imports handler)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcTableServices (Eval)
open HayateRustUllbcNodeServices (libraryAt)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcBranchReads (present read_slot)
open HayateRustUllbcPathData (Row Rows row vector path digests Tree Valid vector_owned
  owned_value path_owned digests_owned digest_owned pointed)
open HayateRustUllbcPathPlan (Event pair single single_fields Separate Pairs Layers TreePlan parents)
open HayateRustUllbcPathOrder (Sorted Small Earlier successors ordered parents_sorted
  parents_small levels bounded distinct)
open HayateRustUllbcPathKeys (Fits faithful unique)
open HayateRustUllbcPhases (phases instructions Phase)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcNodeFields (Args)
open HayateRustUllbcFixedCalls (site)
open HayateRustUllbcPathWalk (PathRun Walk Facts Copied Recorded Emits plain)
open HayateRustUllbcPathStart (Leads follow)
open HayateRustUllbcFixedResponses (local_write)
open HayateRustUllbcVectors (items element push_iff)
open HayateRustUllbcEval (vectorLen)
open HayateRustUllbcDigestAdapters (equal)
open HayateRustUllbcFixedFrame (rootAt ptr)
open HayateRustUllbcMerkleEntry (end_value)
open HayateRustUllbcMerkleTests (word_lt)
open HayateRustUllbcLeafCounter (nonwrapping)
open HayateRustUllbcPathCalls (Operation info localCalls shape request moves moved respond
  observed responding)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n m d u t₀ x y z fuel depth gas ix : Nat}
    {bb : BasicBlock} {inv : Invocation} {l : Layout} {req : Request} {ans : Reply}
    {base mem post after out cur changed : Heap} {r : Next S} {s t : S} {pc : Option Nat}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {eval : Eval} {codec : Codec} {read : Read} {addr a b : Address}
    {vs xs₀ : List Datum} {val : Datum} {rc : Option Receipt}
    {a₀ b₀ g first second root parent : Output} {aux restAux leaves : List Output}
variable {q : Tree} {e e' : Row} {xs ys rows current prev todo : Rows}
    {level height layer idx pos start seen size : Nat}
variable {ev ev' : Event} {es events more later past : List Event}
local notation "run₀" => PathRun codec eval p orders read env cleanup fuel depth
theorem assigned (loc : j ∈ localCalls)
    (ran : block run₀ cleanup method (raw j) mem s = some r)
    (moved₀ : moves j mem = some (request j vs,after))
    (found : respond after vs (info j).op = some ans)
    (used : effects after vs ans.changes = some changed) :
    r.pc = some (info j).next ∧
      r.heap = replace changed (.localSlot (info j).dst) ans.value ∧
      r.receipt = observed j after vs ans := by
  obtain ⟨num,term,dest⟩ := shape loc
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [moves,body,Option.bind_eq_bind,Option.bind_some] at moved₀
  rw [term,num,call,invoke,moved₀,Option.bind_eq_bind,Option.bind_some] at called
  simp only [responding (vs := vs) loc,found,Option.map_some,
    Option.bind_eq_bind,Option.bind_some] at called
  rw [term,leave] at go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj go)
  subst out
  obtain ⟨v,read,called⟩ := Option.bind_eq_some_iff.mp called
  cases present read
  obtain ⟨m,eff,called⟩ := Option.bind_eq_some_iff.mp called
  change effects after vs ans.changes = some m at eff
  cases Option.some.inj (eff.symm.trans used)
  obtain ⟨result,wrote,eq⟩ := Option.bind_eq_some_iff.mp called
  have same := Prod.mk.inj (Option.some.inj eq)
  rw [same.1] at wrote
  exact ⟨pc.symm,local_write dest wrote,(Prod.mk.inj same.2).2.symm⟩
theorem reserved (loc : j ∈ localCalls) (op : (info j).op = .reserve)
    (ran : block run₀ cleanup method (raw j) mem s = some r)
    (moved₀ : moves j mem = some (request j [.bits n],after)) (small : n < 2^64) :
    r.pc = some (info j).next ∧ r.heap = replace after (.localSlot (info j).dst) (vector []) := by
  have found : respond after [.bits n] (info j).op = some ⟨vector [],[]⟩ := by
    rw [op,respond,HayateRustUllbcVectors.eval,ite_eq_left small]
    rfl
  obtain ⟨pc,heap,_⟩ := assigned loc ran moved₀ found (changed := after) rfl
  exact ⟨pc,heap⟩

theorem length (loc : j ∈ localCalls) (op : (info j).op = .length)
    (ran : block run₀ cleanup method (raw j) mem s = some r)
    (moved₀ : moves j mem = some (request j [.pointer a none],after))
    (load : a.load after = some (.vector xs₀)) :
    r.pc = some (info j).next ∧
      r.heap = replace after (.localSlot (info j).dst) (.bits xs₀.length) := by
  have found : respond after [.pointer a none] (info j).op = some ⟨.bits xs₀.length,[]⟩ := by
    simp only [op,respond,vectorLen,Datum.target,Option.bind_eq_bind,Option.bind_some,load]
    rfl
  obtain ⟨pc,heap,_⟩ := assigned loc ran moved₀ found (changed := after) rfl
  exact ⟨pc,heap⟩

theorem indexed (loc : j ∈ localCalls) (op : (info j).op = .index)
    (ran : block run₀ cleanup method (raw j) mem s = some r)
    (moved₀ : moves j mem = some (request j [.pointer a none,.bits n],after))
    (load : a.load after = some (.vector xs₀)) (small : xs₀.length < 2^64)
    (found : xs₀[n]?.bind Datum.present = some val) :
    r.pc = some (info j).next ∧
      r.heap = replace after (.localSlot (info j).dst) (.pointer (.element a n) none) := by
  have got : respond after [.pointer a none,.bits n] (info j).op =
      some ⟨.pointer (.element a n) none,[]⟩ := by
    rw [op,respond,HayateRustUllbcVectors.eval]
    exact HayateRustUllbcVectors.element_iff.mpr ⟨_,_,load,small,found,rfl⟩
  obtain ⟨pc,heap,_⟩ := assigned loc ran moved₀ got (changed := after) rfl
  exact ⟨pc,heap⟩
theorem appended (loc : j ∈ localCalls) (op : (info j).op = .append)
    (ran : block run₀ cleanup method (raw j) mem s = some r)
    (moved₀ : moves j mem = some (request j [ptr d,row e],after))
    (load : after (.localSlot d) = vector xs) (small : xs.length + 1 < 2^64) :
    r.pc = some (info j).next ∧
      r.heap = replace (replace after (.localSlot d) (vector (xs ++ [e])))
        (.localSlot (info j).dst) (.tuple []) := by
  let ans := HayateRustUllbcVectors.update ((xs ++ [e]).map row)
  have got : respond after [ptr d,row e] (info j).op = some ans := by
    rw [op,respond]
    apply push_iff.mpr
    refine ⟨xs.map row,?_,by rwa [List.length_map],rfl,?_⟩
    · change (after (.localSlot d)).present = _
      rw [load]
      rfl
    simp only [ans,List.map_append,List.map_cons,List.map_nil]
  let changed := replace after (.localSlot d) (vector (xs ++ [e]))
  have used : effects after [ptr d,row e] ans.changes = some changed := rfl
  obtain ⟨pc,heap,_⟩ := assigned loc ran moved₀ got used
  exact ⟨pc,heap⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathVectors
