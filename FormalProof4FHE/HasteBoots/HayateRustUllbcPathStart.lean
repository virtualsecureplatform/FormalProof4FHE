module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathWalk

@[expose] public section
/-!
# Follow the actual preconditions and index copies in a Merkle run
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathStart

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
open HayateRustUllbcMerkleDepth (first)
open HayateRustUllbcMerkleEmpty (testing nonempty)
open HayateRustUllbcMerkleLengths (index_length leaf_length comparing)
open HayateRustUllbcMerkleCursor (start)
open HayateRustUllbcMerkleTests (measure continues measure_exit complete)
open HayateRustUllbcMerkleBreaks (jump18 jump28 jump37)
open HayateRustUllbcMerkleBounds (current previous)
open HayateRustUllbcMerkleRead (copied)
open HayateRustUllbcMerkleCompare (range_check has_previous order_check)
open HayateRustUllbcMerkleIteration (increment)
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
def Leads (h : Handler S) (cleanup : Dispose)
    (j : Nat) (mem : Heap) (s : S) (k : Nat) (after : Heap) (t : S) :=
  ∀ {es}, Walk h cleanup (some k) after t es → Walk h cleanup (some j) mem s es

theorem follow (ran : block h cleanup method (raw j) mem s = some r)
    (tail : Accept h cleanup n r.pc r.heap r.state)
    (go : r.pc = some k) (facts : Facts j mem r.heap) (quiet : j ≠ 103) :
    Accept h cleanup n (some k) r.heap r.state ∧ Leads h cleanup j mem s k r.heap r.state := by
  refine ⟨go ▸ tail,fun walk => plain ran facts quiet ?_⟩
  rwa [go]

theorem index_now (c : Cursor base l k mem) (lt : k < l.ids.length)
    (at₀ : mem (.localSlot 23) = .bits k) : Copied 20 0 22 mem := by
  intro svc out run
  have step₀ := copied c.toContext at₀ lt 22
  have eq : ((phases method (raw 20)).take 1).foldlM (tick svc) mem =
      some (replace mem (.localSlot 22) (.bits l.ids[k])) := by
    let op := Step.assign (.slot 22 827) (.use (.copy (HayateRustUllbcMerkleRead.atIndex 23)) true)
    change [⟨[],.localStep op⟩].foldlM (tick svc) mem = _
    rw [List.foldlM_cons]
    have head : tick svc mem ⟨[],.localStep op⟩ = _ := step₀
    rw [head]
    rfl
  cases Option.some.inj (run.symm.trans eq)
  exact ⟨_,rfl⟩

theorem index_prev (c : Cursor base l k mem) (lt : k < l.ids.length)
    (at₀ : mem (.localSlot 33) = .bits (k-1)) : Copied 32 0 32 mem := by
  intro svc out run
  have step₀ := copied c.toContext at₀ (by omega) 32
  have eq : ((phases method (raw 32)).take 1).foldlM (tick svc) mem =
      some (replace mem (.localSlot 32) (.bits (l.ids[k-1]'(by omega)))) := by
    let op := Step.assign (.slot 32 827) (.use (.copy (HayateRustUllbcMerkleRead.atIndex 33)) true)
    change [⟨[],.localStep op⟩].foldlM (tick svc) mem = _
    rw [List.foldlM_cons]
    have head : tick svc mem ⟨[],.localStep op⟩ = _ := step₀
    rw [head]
    rfl
  cases Option.some.inj (run.symm.trans eq)
  exact ⟨_,rfl⟩
theorem entrance (ctx : Context base l mem) (valid : Validated l)
    (ok : Accept run₀ cleanup gas (some 0) mem s) :
    ∃ n after t, Cursor base l 0 after ∧ Accept run₀ cleanup n (some 14) after t ∧
      Leads run₀ cleanup 0 mem s 14 after t := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,c⟩ := first ctx ran
  rw [ite_eq_right (Nat.not_lt.mpr valid.shallow)] at go
  obtain ⟨tail,l₀⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,c,bit⟩ := testing (eval := eval)
    (p := HayateRustUllbcFixedServices.install codec (HayateRustUllbcNodeServices.install p))
    (orders := orders) (env := HayateRustUllbcDigestSites.separate
      (HayateRustUllbcHashState.service read) env) (depth := depth) (fuel := fuel) c ran
  have ne : l.ids.length ≠ 0 := fun e => valid.nonempty (List.length_eq_zero_iff.mp e)
  have fact : r.heap (.localSlot 8) = .bits 0 := by
    simp only [bit,beq_eq_false_iff_ne.mpr ne,Bool.toNat_false]
  obtain ⟨tail,l₂⟩ := follow ran tail go fact (by decide)
  obtain ⟨_,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := nonempty c bit ran
  rw [ite_eq_right ne] at go
  obtain ⟨tail,l₅⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,c,a⟩ := index_length c ran
  obtain ⟨tail,l₇⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,c,b,a⟩ := leaf_length c a ran
  obtain ⟨tail,l₉⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := comparing c a b ran
  rw [ite_eq_right (not_not.mpr valid.matched)] at go
  obtain ⟨tail,l₁₁⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,_,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := start c valid.shallow ran
  obtain ⟨tail,l₁₃⟩ := follow ran tail go trivial (by decide)
  exact ⟨_,r.heap,r.state,c,tail,fun walk => l₀ (l₂ (l₅ (l₇ (l₉ (l₁₁ (l₁₃ walk))))))⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathStart
