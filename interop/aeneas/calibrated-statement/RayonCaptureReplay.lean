namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

inductive RayonCapturedEvent where
  | enter (length budget : Nat) (migrated : Bool) (cancel : Nat)
  | fork (midpoint rightBudget leftBudget rightLength leftLength : Nat) (shared : Bool)
  | publish (cancelBefore : Nat) (error : String)
  | returned (error : Option String)

private structure CapturedBranch where
  start : Nat
  length : Nat
  budget : Nat
  entered : Option (Bool × Bool) := none
  children : Bool := false
  error : Option String := none
  returned : Option (Option String) := none

private abbrev CapturedPath := List Bool
private abbrev CapturedBranches := List (CapturedPath × CapturedBranch)
private abbrev CapturedBridgeEvents := List (CapturedPath × RayonBridgeEvent Nat String)

private def captureUsize (n : Nat) : Option Std.Usize :=
  if h : n ≤ UScalar.cMax .Usize then some (UScalar.ofNat n h) else none

private def capturedBranchAt (branches : CapturedBranches) (path : CapturedPath) :
    Option CapturedBranch :=
  (branches.find? (fun entry => entry.1 == path)).map Prod.snd

private def lowerCapturedEvent (threads : Std.Usize)
    (capture : List (CapturedPath × RayonCapturedEvent))
    (state : CapturedBranches × CapturedBridgeEvents)
    (entry : CapturedPath × RayonCapturedEvent) : Option (CapturedBranches × CapturedBridgeEvents) := do
  let (branches, events) := state
  let (path, event) := entry
  let branch ← capturedBranchAt branches path
  if branch.returned.isSome then none else
  let save := fun next emitted => ((path, next) :: branches, emitted)
  let emit := fun e => (path, e) :: events
  match event with
  | .enter length budget migrated cancel =>
    if branch.entered.isSome || length != branch.length || budget != branch.budget || cancel > 1 then none else
    let full := cancel == 1
    let next := { branch with entered := some (migrated, full) }
    let loads := emit (.publication (.loadCancel full))
    let forks := capture.any fun (candidate, observation) =>
      candidate == path && (match observation with | .fork .. => true | _ => false)
    if full || forks then some (save next loads) else
      let budget ← captureUsize budget
      some (save next ((path, .decision migrated threads false budget) :: loads))
  | .fork midpoint rightBudget leftBudget rightLength leftLength shared =>
    let some (migrated, false) := branch.entered | none
    if branch.children || branch.error.isSome || !shared || midpoint != branch.length / 2 ||
        leftLength != midpoint || rightLength != branch.length - midpoint || leftBudget != rightBudget then none else
    let budget ← captureUsize leftBudget
    let length ← captureUsize branch.length
    let (updated, recorded) := save { branch with children := true } (emit (.decision migrated threads true budget))
    some (((path ++ [false]), ⟨branch.start, leftLength, leftBudget, none, false, none, none⟩) ::
      ((path ++ [true]), ⟨branch.start + midpoint, rightLength, rightBudget, none, false, none, none⟩) ::
      updated, (path, .publication (.observe (.step (.split length)))) :: recorded)
  | .publish before error =>
    let some (_, false) := branch.entered | none
    if branch.children || branch.error.isSome || before > 1 then none else
    some (save { branch with error := some error }
      ((path, .publication .publishError) :: emit (.publication (.returnedError branch.start error))))
  | .returned value =>
    let (_, full) ← branch.entered
    let next := { branch with returned := some value }
    if branch.children then
      let left ← capturedBranchAt branches (path ++ [false])
      let right ← capturedBranchAt branches (path ++ [true])
      let first ← left.returned
      let second ← right.returned
      if value == first.orElse (fun () => second) then some (save next events) else none
    else if full then
      if value.isNone then some (save next (emit (.publication (.observe (.exit (some true)))))) else none
    else
      if branch.error.isSome && value == branch.error then
        some (save next (emit (.publication (.observe (.exit none)))))
      else none

/-- Check recorded branch geometry and returns, then run the bridge and
publication checkers on the resulting events. Return the joined error
and the completed job slots in producer order. -/
def replayCapturedRayonRejection (workers length : Nat)
    (capture : List (CapturedPath × RayonCapturedEvent)) : Option (String × List Nat) := do
  let threads ← captureUsize workers
  let len ← captureUsize length
  let (branches, events) ← capture.foldlM (lowerCapturedEvent threads capture)
    ([([], ⟨0, length, workers, none, false, none, none⟩)], [])
  let root ← capturedBranchAt branches []
  let some (some error) := root.returned | none
  let some (true, drive) := replayRayonBridgeEvents (List.range length) 1#usize len len threads events.reverse
    | none
  let ok (.Err joined) := drive.reduction.returned | none
  if error == joined then some (joined, drive.completed.map Prod.fst) else none

end HasteBootsExtractedStatement
