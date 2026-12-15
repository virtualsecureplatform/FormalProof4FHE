module
public import FormalProof4FHE.HasteBoots.WhirHonestLogs

@[expose] public section
/-! Compose the checked prelude with both registered replays in one
world. The observation history is determined by those computations. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCombined
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Branch)
open WhirHonestStageSampler (replay)
open WhirHonestLogs (history Local truthful)
open WhirHonestPointers (Plan)
open WhirSharedMachine (shared)
open WhirPreludeTrace (events)
open WhirForkExecution (Check next Passed)
open WhirGroundQueries (answer)
open WhirHonestLoop (Run pure_run)
open WhirRootRegistration (packets)
open WhirFixedAssignment (Fixed compiled)
open WhirAuxFork (Parent)
open WhirMultiplicity (Body)
noncomputable section

variable (w : World)

theorem observed {A : Type} {p : Check A} {x : A} (h : answer p w = some x) :
    Run w p x (events w p) :=
  Prod.ext h rfl

theorem stage {s : Setup} {n m r : ℕ} {c : Chain s n m} {d : Data s}
    {spec : Spec d.shape.extra r} {pr : Digest} {fuel : ℕ} {a : Memory}
    {b : Branch c d spec} {x : Plan s r} (h : Local pr fuel a b x w) :
    Run w (replay spec pr fuel b.payload) b.payload.out (history pr fuel b w) := by
  obtain ⟨plan,_,run,_⟩ := h.emitted.sampled
  exact observed w (WhirHonestStageSampler.passed _ _ _ _ plan run).1

variable (u : Fixed) (p : Parent)

def program : Check (Parent × Body u.base.k) :=
  next (WhirHonestPrelude.run u) fun res =>
  let pkg := packets u.base.reg res.1
  next (replay _ u.base.d u.base.fuel pkg.left.payload) fun _ =>
  next (replay _ u.base.d u.base.fuel pkg.right.payload) fun _ =>
  .pure (some res)

def log :=
  let pkg := packets u.base.reg p
  events w (WhirHonestPrelude.run u) ++
    (history u.base.d u.base.fuel pkg.left w ++ history u.base.d u.base.fuel pkg.right w)

variable {b : Plan (compiled u).br (compiled u).rl}
    {d : Plan (compiled u).ks (compiled u).rr} {body : Body u.base.k}

theorem combined (hit : answer (WhirHonestPrelude.run u) w = some (p,body))
    (left : Local u.base.d u.base.fuel u.aux (packets u.base.reg p).left b w)
    (right : Local u.base.d u.base.fuel u.aux (packets u.base.reg p).right d w) :
    Run w (program u) (p,body) (log w u p) := by
  have l := stage w left
  have r := stage w right
  unfold program log
  refine WhirHonestLoop.join (observed w hit) (WhirHonestLoop.join l ?_)
  rw [← List.append_nil (history _ _ _ w)]
  exact WhirHonestLoop.join r (pure_run _ _)

theorem agrees : ObservationReplay.Agrees (shared w) (log w u p) :=
  (ObservationReplay.agrees_append _ _ _).mpr ⟨truthful _ _,
    (ObservationReplay.agrees_append _ _ _).mpr ⟨truthful _ _,truthful _ _⟩⟩

theorem prelude (hit : answer (WhirHonestPrelude.run u) w = some (p,body)) :
    Passed w (log w u p) (WhirHonestPrelude.run u) (p,body) :=
  ⟨hit,List.sublist_append_left _ _⟩

theorem fields
    (left : Local u.base.d u.base.fuel u.aux (packets u.base.reg p).left b w)
    (right : Local u.base.d u.base.fuel u.aux (packets u.base.reg p).right d w) :
    WhirHonestResolved.Fields u.base.d u.base.fuel u.aux (packets u.base.reg p).left b w (log w u p) ∧
    WhirHonestResolved.Fields u.base.d u.base.fuel u.aux (packets u.base.reg p).right d w (log w u p) :=
  ⟨WhirHonestLogs.extend _ _ _ _ _ _ left
    ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)) (agrees w u p),
    WhirHonestLogs.extend _ _ _ _ _ _ right
    ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)) (agrees w u p)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCombined
