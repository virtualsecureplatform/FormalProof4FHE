module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenStage

@[expose] public section
/-!
# Advance the extension-opening invariant on every accepted machine step
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenProgress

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
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → Output}
open HayateRustUllbcOpenStage (Pre Prefix At Advanced Reached nextIndex leaves route)
open HayateRustUllbcOpenSuccess (Accept)
open HayateRustUllbcOpenLeaf (Hashes)
open HayateRustUllbcOpenVote (Authenticated)
local notation "nextPC" => HayateRustUllbcOpenStage.target

theorem vote_true (safe : SafeDrop cleanup) (fr : Frame x base mem)
    (pass : Accept h cleanup (some 34) mem s) :
    mem (.localSlot 51) = .bits 1 := by
  obtain ⟨_,ran,tail⟩ := pass.step
  rcases HayateRustUllbcOpenVote.vote fr ran with ⟨_,yes,_⟩|⟨pc,_⟩
  · exact yes
  rw [pc] at tail
  exact (HayateRustUllbcOpenSuccess.reject safe (.inr rfl) tail).elim

theorem progress (safe : SafeDrop cleanup) (ok : Stored x base)
    (cert : Hashes (libraryAt codec full eval p orders read env) cleanup fuel x base f)
    (stage : Reached (libraryAt codec full eval p orders read env) cleanup fuel x base f mem n
      (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r)
    (tail : Accept (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup r.pc r.heap r.state) :
    Advanced (libraryAt codec full eval p orders read env) cleanup fuel x base f n j r := by
  obtain ⟨pre,at₀⟩ := stage
  unfold Advanced
  cases at₀ with
  | initial fr =>
    obtain ⟨next₀,pc⟩ := HayateRustUllbcOpenChoice.choice ok fr ran
    rw [pc] at tail ⊢
    cases yes : x.sent <;> rw [yes] at tail
    · exact (HayateRustUllbcOpenSuccess.impossible tail).elim
    exact ⟨rfl,pre,.sent next₀ yes⟩
  | sent fr yes =>
    obtain ⟨next₀,pc,count⟩ := HayateRustUllbcOpenSize.count_rows ok fr yes ran
    rw [pc]
    exact ⟨rfl,pre,.rows next₀ count⟩
  | rows fr count =>
    obtain ⟨next₀,pc,l,r⟩ := HayateRustUllbcOpenLengths.expected_count fr count ran
    rw [pc]
    exact ⟨rfl,pre,.sizes next₀ l r⟩
  | sizes fr l r =>
    obtain ⟨next₀,pc⟩ := HayateRustUllbcOpenCompare.same_count ok fr l r ran
    rw [pc] at tail ⊢
    split at tail
    · exact (HayateRustUllbcOpenSuccess.enough tail).elim
    rename_i eq
    rw [ite_eq_right eq]
    have zero : n = 0 := pre
    subst n
    exact ⟨rfl,⟨⟨fr.some₀,not_ne_iff.mp eq,Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim⟩,rfl⟩,
      .matched next₀⟩
  | matched fr =>
    obtain ⟨next₀,pc,c⟩ := HayateRustUllbcOpenLengths.capacity fr ran
    rw [pc]
    exact ⟨rfl,pre,.reserve next₀ c⟩
  | reserve fr num =>
    obtain ⟨next₀,pc,v⟩ := HayateRustUllbcOpenSelect.capacity ok fr num ran
    rw [pc]
    exact ⟨rfl,pre,.empty next₀ v⟩
  | empty fr v =>
    obtain ⟨next₀,pc⟩ := HayateRustUllbcOpenSelect.start fr v ran
    rw [pc]
    obtain ⟨cov,eq⟩ : Prefix x n ∧ n = 0 := pre
    subst n
    exact ⟨rfl,cov,.loop next₀⟩
  | loop fr =>
    obtain ⟨next₀,pc,l,r⟩ := HayateRustUllbcOpenLengths.guard fr ran
    rw [pc]
    exact ⟨rfl,pre,.test next₀ l r⟩
  | test fr l r =>
    have cov : Prefix x n := pre
    obtain ⟨next₀,pc⟩ := HayateRustUllbcOpenCompare.has_next ok fr cov.le l r ran
    rw [pc]
    refine ⟨rfl,?_⟩
    split
    · exact ⟨pre,.more next₀ (by assumption)⟩
    rename_i off
    exact ⟨pre,.stop next₀ (Nat.le_antisymm cov.le (Nat.le_of_not_gt off))⟩
  | more fr live =>
    have cov : Prefix x n := pre
    have lt : n < x.rows.length := cov.count.symm ▸ live
    obtain ⟨next₀,pc,ptr₀⟩ :=
      HayateRustUllbcOpenSelect.select ok fr (List.getElem?_eq_getElem lt) ran
    rw [pc]
    exact ⟨rfl,pre,.picked next₀ live ptr₀⟩
  | stop fr eq =>
    obtain ⟨next₀,pc⟩ := HayateRustUllbcOpenPush.leave_loop fr (.inl rfl) ran
    rw [pc]
    exact ⟨rfl,pre,.exit₀ next₀ eq⟩
  | picked fr live slot =>
    have cov : Prefix x n := pre
    have lt : n < x.rows.length := cov.count.symm ▸ live
    have hit := List.getElem?_eq_getElem lt
    obtain ⟨next₀,pc,picked,size⟩ := HayateRustUllbcOpenSelect.width_of_row ok fr hit slot ran
    rw [pc]
    exact ⟨rfl,pre,.width next₀ live picked _ hit size⟩
  | exit₀ fr done =>
    obtain ⟨next₀,pc,l,r⟩ := HayateRustUllbcOpenLengths.total fr ran
    rw [pc]
    exact ⟨rfl,pre,.total next₀ done l r⟩
  | width fr live slot row hit size =>
    obtain ⟨next₀,picked,pc⟩ := HayateRustUllbcOpenCompare.same_width ok fr
      (List.mem_of_getElem? hit) slot size ran
    rw [pc] at tail ⊢
    split at tail
    · exact (HayateRustUllbcOpenSuccess.no_break safe ok next₀ live tail).elim
    rename_i eq
    rw [ite_eq_right eq]
    exact ⟨rfl,pre,.verified next₀ live row hit (not_ne_iff.mp eq) picked⟩
  | total fr done l r =>
    obtain ⟨next₀,pc,_⟩ := HayateRustUllbcOpenSuccess.complete safe ok fr done.le l r ran tail
    rw [pc]
    exact ⟨rfl,pre,.leaves₀ next₀ done⟩
  | verified fr live row hit valid slot =>
    obtain ⟨next₀,pc⟩ := HayateRustUllbcOpenLane.bounds fr slot ran
    rw [pc]
    exact ⟨rfl,pre,.access next₀ live row hit valid⟩
  | leaves₀ fr done =>
    have len := (HayateRustUllbcOpenStage.length f n).trans done
    obtain ⟨next₀,pc⟩ := HayateRustUllbcOpenView.leaves ok fr len ran
    rw [pc]
    exact ⟨rfl,pre,.path₀ next₀ done⟩
  | access fr live row hit valid =>
    have key := List.getElem?_eq_getElem live
    obtain ⟨next₀,pc⟩ := HayateRustUllbcOpenLane.ready ok fr key hit ran
    rw [pc]
    exact ⟨rfl,pre,.child _ row next₀ live key hit valid⟩
  | path₀ fr done =>
    have len := (HayateRustUllbcOpenStage.length f n).trans done
    obtain ⟨next₀,pc,auth⟩ := HayateRustUllbcOpenVote.checked_path ok fr len ran
    rw [pc] at tail ⊢
    have yes := vote_true safe next₀ tail
    exact ⟨rfl,pre,.checked next₀ done yes (auth yes)⟩
  | child idx row fr live key hit valid =>
    obtain ⟨next₀,pc⟩ := HayateRustUllbcOpenLeaf.hashed cert fr key hit ran
    rw [pc]
    exact ⟨rfl,pre,.hashed next₀ live row hit valid⟩
  | checked fr done yes auth =>
    rcases HayateRustUllbcOpenVote.vote fr ran with ⟨pc,_,next₀⟩|⟨_,no⟩
    · rw [pc]
      exact ⟨rfl,pre,.success₀ next₀ done auth⟩
    rw [yes] at no
    cases no
  | hashed fr live row hit valid =>
    obtain ⟨next₀,pc⟩ := HayateRustUllbcOpenPush.append ok fr
      (HayateRustUllbcOpenStage.length f n) live ran
    rw [pc]
    rw [← HayateRustUllbcOpenStage.append] at next₀
    exact ⟨rfl,pre,.advanced next₀ live row hit valid⟩
  | success₀ fr done auth =>
    obtain ⟨pc,res⟩ := HayateRustUllbcOpenDrop.drop_success safe fr ran
    rw [pc]
    exact ⟨rfl,pre,.cleared done res auth⟩
  | advanced fr live row hit valid =>
    obtain ⟨next₀,pc⟩ := HayateRustUllbcOpenPush.advance ok fr live ran
    rw [pc]
    exact ⟨rfl,Prefix.extend pre live hit valid,.loop next₀⟩
  | cleared done res auth =>
    obtain ⟨pc,out⟩ := HayateRustUllbcOpenDrop.finish (.inr rfl) ran
    rw [pc]
    exact ⟨rfl,pre,.finished done (out.trans res) auth⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenProgress
