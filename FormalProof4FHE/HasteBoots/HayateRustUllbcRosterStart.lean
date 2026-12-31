module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterState

@[expose] public section
/-!
# Measure, allocate and borrow the context slice
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterStart

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec Buffers standard owned range writeBytes lengthResult)
open NativeTranscript (utf8)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec full : Codec} {buf : Buffers} {len : Option Nat} {z : Output}

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)

open HayateRustUllbcRosterFrame
variable {f : Kind} {x : Batch} {e : Entry}
open HayateRustUllbcRosterState

def initialMoves (f : Kind) (mem : Heap) :=
  (((raw (method f) 0).body.take 12).foldlM step mem).getD mem

def reborrowSlice (dst ty inner : Nat) :=
  Step.assign (.slot 4 dst) (.ref .shared (.deref (.slot 1 ty) inner)
    (.copy (.metadata (.slot 1 ty) 827)))

def borrow : Kind → Step
  | .manifest => reborrowSlice 19301 27947 109624
  | .direct => reborrowSlice 21590 29200 8699
  | .stacked => reborrowSlice 80626 58900 39864

theorem measure (im : Mirror base mem) (src : Source x mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 0 mem s r) :
    Advanced f x base 0 0 r := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have ex : (step (initialMoves f mem) (borrow f) >>= some) = some cur := by
    cases f <;> exact body
  have arg : initialMoves f mem (.localSlot 1) = .pointer x.target (some x.rows.length) := by
    cases f <;> exact src
  cases f <;> rw [borrow,reborrowSlice,reborrow arg] at ex <;> cases ex
  all_goals
    have eq := (Prod.mk.inj (Option.some.inj called)).1
    subst out
    obtain ⟨pc₀,mem₀⟩ := Prod.mk.inj (Option.some.inj go)
    unfold Advanced
    rw [← pc₀,← mem₀]
    refine ⟨rfl,Phase.measured ?_ src rfl rfl⟩
    intro q
    refine Eq.trans ?_ (im q)
    cases q <;> rfl

theorem allocate (st : Stored f x base) (im : Mirror base mem) (src : Source x mem)
    (count : mem (.localSlot 3) = .bits x.rows.length)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 2 mem s r) :
    Advanced f x base 0 2 r := by
  let m := movedHeap f 2 (replace mem (.localSlot 3) (.bits x.rows.length))
  have moved : moves (method f) 2 mem = some (request (method f) 2 [.bits x.rows.length],m) := by
    conv => lhs; rw [← overwrite count]
    cases f <;> rfl
  have got : response codec p read s (method f) 2 m [.bits x.rows.length] =
      some (⟨.vector [],[]⟩,s) := by
    have ok : (HayateRustUllbcVectors.eval m .withCapacity [.bits x.rows.length]).map
        (fun x => (x,s)) = some (⟨.vector [],[]⟩,s) := by
      rw [HayateRustUllbcVectors.eval,ite_eq_left st.fits]
      rfl
    cases f <;> exact ok
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel)
    ran moved got (changed := m) rfl
  unfold Advanced
  rw [heap,pos]
  cases f <;> refine ⟨rfl,Phase.allocated ?_ src rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (im q)
    cases q <;> rfl

theorem iterator (im : Mirror base mem) (src : Source x mem)
    (empty : mem (.localSlot 2) = .vector [])
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 4 mem s r) :
    Advanced f x base 0 4 r := by
  rw [Source] at src
  let m := movedHeap f 4 (replace mem (.localSlot 1) (.pointer x.target (some x.rows.length)))
  let vs := [Datum.pointer x.target (some x.rows.length)]
  have moved : moves (method f) 4 mem = some (request (method f) 4 vs,m) := by
    conv => lhs; rw [← overwrite src]
    cases f <;> rfl
  have got : response codec p read s (method f) 4 m vs = some (⟨x.iterator 0,[]⟩,s) := by
    cases f <;> rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel)
    ran moved got (changed := m) rfl
  unfold Advanced
  rw [heap,pos]
  cases f <;> refine ⟨rfl,Phase.range ?_ rfl empty rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (im q)
    cases q <;> rfl

theorem initial (im : Mirror base mem) (empty : mem (.localSlot 2) = .vector [])
    (iter : mem (.localSlot 5) = x.iterator 0)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 6 mem s r) :
    Advanced f x base 0 6 r := by
  let m := replace mem (.localSlot 5) (x.iterator 0)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 6) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite iter]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.loop ⟨⟨?_⟩,empty,rfl,Nat.zero_le _⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterStart
