module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyCompare
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyContext

@[expose] public section
/-!
# Dereference the key vector and borrow the full slice for key_columns
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyColumns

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


open HayateRustUllbcKeyServices (columns shifted_columns)
open HayateRustUllbcKeyFrame
variable {x : Input} {f : Side}
open HayateRustUllbcKeyState

open HayateRustUllbcKeyServices (install)

def movedHeap (f : Side) (mem : Heap) :=
  ((moves (method f) 16 mem).map Prod.snd).getD mem

theorem narrow (fr : Live x base mem) (st : Stored f x base) (ok : x.expected = x.context)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 16 mem s r) :
    Advanced f x base 16 r := by
  let m := movedHeap f (replace (replace mem (.localSlot 1) x.shifted) (.localSlot 2) x.descriptor)
  let vs := [Datum.pointer (x.keys f) none]
  have moved : moves (method f) 16 mem = some (request (method f) 16 vs,m) := by
    conv => lhs; rw [← overwrite fr.param]
    have key : replace mem (.localSlot 1) x.shifted (.localSlot 2) = x.descriptor := fr.key
    conv => lhs; rw [← overwrite key]
    cases f <;> rfl
  have im : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases f <;> cases q <;> rfl
  obtain ⟨ans,changed,got,eff,heap,pos,_⟩ := replied (by cases f <;> decide +kernel) ran moved
  have eq : response codec p read s (method f) 16 m vs =
      (HayateRustUllbcVectors.borrowed m (x.keys f)).map fun r => (r,s) := by cases f <;> rfl
  have h : (x.keys f).load m = some (.vector (x.roots.map (value push))) := by
    have stored := (visible im).load st.roots
    rwa [value,map_eq] at stored
  rw [eq,HayateRustUllbcVectors.borrowed,items,h] at got
  simp only [Option.bind_eq_bind,Option.bind_some,List.length_map] at got
  split at got
  · simp only [Option.bind_some,List.length_map,Option.pure_def,Option.map_some,Option.some.injEq,Prod.mk.injEq] at got
    rw [← got.1] at heap eff
    have same : m = changed := Option.some.inj eff
    unfold Advanced
    rw [pos,heap,← same]
    cases f <;> exact ⟨rfl,.slice rfl rfl ok⟩
  contradiction

theorem build (arg : mem (.localSlot (f.pick 20 19)) = x.shifted)
    (roots : mem (.localSlot (f.pick 22 21)) = x.span f) (ok : x.expected = x.context)
    (ran : Ran codec full eval p orders read (install env) cleanup fuel depth (method f) 21 mem s r) :
    Advanced f x base 21 r := by
  let m := replace mem (.localSlot (f.pick 21 20)) (x.span f)
  let bb := raw (method f) 21
  let h := handler (libraryAt codec full eval p orders read (install env)) cleanup fuel depth
  have reb := reborrow (mem := mem) (src := f.pick 22 21) (dst := f.pick 21 20)
    (ty := 19513) (dest := 19512) (inner := 8219) (word := 827) (b := x.keys f)
    (n := x.roots.length) roots
  have body : bb.body.foldlM step mem = some (replace m (.localSlot (f.pick 23 22)) .vacant) := by
    cases f <;> unfold bb <;>
      change (step mem _).bind _ = _ <;> erw [reb] <;> rfl
  rw [Ran,block,body] at ran
  have arg₀ : m (.localSlot (f.pick 20 19)) = x.shifted := by cases f <;> exact arg
  rw [← overwrite arg₀] at ran
  have sl : replace m (.localSlot (f.pick 20 19)) x.shifted
      (.localSlot (f.pick 21 20)) = x.span f := by cases f <;> rfl
  rw [← overwrite sl] at ran
  cases f <;> cases ran <;> exact ⟨rfl,.batched rfl ok⟩

theorem finish (val : mem (.localSlot (f.pick 19 18)) = x.batch f)
    (ok : x.expected = x.context)
    (ran : block h cleanup (method f) (raw (method f) 23) mem s = some r) :
    Advanced f x base 23 r := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;> exact ⟨rfl,.finished rfl ok⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyColumns
