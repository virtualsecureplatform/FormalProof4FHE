module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeStage

@[expose] public section
/-! Recover the exact input of the GKR mu challenge from a completed
branch log and install it at the start of a native stage. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeAnchor
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Branch)
open WhirHonestNativeStage (Stage branch)
open WhirHonestCompleteAnchor (Includes)
open WhirLookupRetry (challenges)
open WhirLookupLayout (rows)
open WhirLookupTop (frame)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirHonestLoop (Run parts)
open WhirDeltaParent (Parent child)
open WhirDeltaExecution (beginChild Built)
open WhirHonestChainWriter (write Flags)
open WhirHonestBranchProducer (produce)
open WhirHonestPointers (Plan)
open WhirGroundQueries (answer)
open WhirPreludeCases (tape)
open WhirSharedMachine (shared)
open WhirHonestNativeAllocation (equations gates)
noncomputable section

variable {s : Setup} {n m r : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (p : Parent) (w : World) (c : Chain s n m)

def head : Input :=
  let draws := challenges pr fuel attempts _ (rows s.keys) (child pr p w).input
  ((answer draws w).map Prod.fst).getD [] ++ frame c.stage.top

theorem includes (b : Branch s) (same : b.parent = p) (tail : Input) :
    Includes pr fuel attempts w b c (head pr fuel attempts p w c ++ tail) := by
  intro first found
  rw [same] at found
  unfold head
  dsimp only
  rw [found]
  exact List.prefix_append _ _

variable (a : WhirOtp.Memory) (x : Plan s r) (f : Flags s) (d : Data s)
    (msg : WhirTerminalWire.Message d) {b : Chain s n m} {out : Built}
    {obs : List Observation}

def logged (b : Chain s n m) (log : List Observation) :=
  head pr fuel attempts p (tape log) (write b a x f)

theorem sameHead (run : Run w (produce pr fuel attempts p c a x f d msg) (b,out) obs) :
    logged pr fuel attempts p a x f b obs =
      head pr fuel attempts p w (write b a x f) := by
  have tr := (OracleProgram.run_replay (produce pr fuel attempts p c a x f d msg)).truthful (shared w)
  unfold Run at run
  rw [run] at tr
  have agree := WhirPreludeCases.truthful (u := w) (l := obs) tr
  obtain ⟨base,z,_,gen,_,_,_⟩ :=
    (WhirHonestBranchProducer.exact_run pr fuel attempts p c a x f d msg).mp run
  unfold WhirHonestDeltaSampler.generate at gen
  obtain ⟨⟨mid,u⟩,_,l3,prep,_,e⟩ := parts gen
  obtain ⟨first,l0,l1,l2,start,draw,_,_,h⟩ :=
    WhirHonestLookupSampler.recorded pr fuel attempts p c a x f prep
  conv at agree => arg 2; rw [e,h]
  have pre := (ObservationReplay.agrees_append _ _ _).mp agree |>.1
  have ok := (ObservationReplay.agrees_append _ _ _).mp pre
  have st := (OracleProgram.run_replay (beginChild pr p)).replay (shared w) (shared (tape obs))
  have ds := (OracleProgram.run_replay (challenges pr fuel attempts _ (rows s.keys)
    (child pr p w).input)).replay (shared w) (shared (tape obs))
  unfold Run at start draw
  rw [start] at st
  rw [draw] at ds
  have childEq : child pr p (tape obs) = child pr p w := by
    have v := congrArg Prod.fst (st ok.1)
    have actual : answer (beginChild pr p) (tape obs) = some (child pr p (tape obs)) := by
      unfold answer beginChild
      rw [OracleProgram.run_bind,ObservationReplay.run_bind]
      exact WhirDeltaParent.actual _ _ _
    exact Option.some.inj (actual.symm.trans v)
  have back := congrArg Prod.fst (ds ((ObservationReplay.agrees_append _ _ _).mp ok.2).1)
  unfold logged head answer
  rw [childEq]
  dsimp only
  rw [back,draw]

theorem fromLog (run : Run w (produce pr fuel attempts p c a x f d msg) (b,out) obs)
    (log : List Observation) (truth : ObservationReplay.Agrees (shared w) log)
    (sub : obs.Sublist log) :
    logged pr fuel attempts p a x f b log = head pr fuel attempts p w (write b a x f) := by
  have replay := (OracleProgram.run_replay (produce pr fuel attempts p c a x f d msg)).replay
    (shared w) (shared (tape log))
  unfold Run at run
  rw [run] at replay
  have again : Run (tape log) (produce pr fuel attempts p c a x f d msg) (b,out) obs :=
    replay (fun _ m => WhirPreludeCases.truthful truth _ (sub.subset m))
  exact (sameHead pr fuel attempts p (tape log) c a x f d msg again).symm.trans
    (sameHead pr fuel attempts p w c a x f d msg run)

variable {c0 : Chain s equations gates} {d0 : Data s} (v : Stage c0 d0 r) (bs : Input)

def attach : Stage c0 d0 r where
  cfg := {v.cfg with headBytes := bs.length}
  routes := v.routes
  reg := v.reg
  source := ⟨v.source.src,bs,v.source.middle,v.source.suffix,rfl,v.source.width⟩
  tails := v.tails
  bounded := v.bounded
  member := v.member

theorem installed : (branch (attach v bs)).payload.head = bs := rfl

theorem anchored (run : Run w (produce pr fuel attempts p c a x f d msg) (b,out) obs)
    (z : Branch s) (eq : z.parent = p) (tail : Input) :
    Includes pr fuel attempts w z (write b a x f)
      (branch (attach v (logged pr fuel attempts p a x f b obs ++ tail))).payload.head := by
  rw [installed,sameHead pr fuel attempts p w c a x f d msg run]
  exact includes pr fuel attempts p w (write b a x f) z eq tail

section
open WhirHonestCommitPlan (Fields context)
open WhirHonestPackageSampler (Recipe left right)
open WhirHonestProducerPair (generate)
open WhirStageReader (Spec)
variable {t : Setup} {i k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (u : Recipe l z s t n m k) (h : Fields i k) (v0 : Fin 4 → Digest)
    (seed : Chain t n m) (b0 : Chain s n m) (b1 : Chain t n m)

def heads (log : List Observation) :=
  (logged pr fuel attempts (context h v0 h.br (v0 1)) a (left u) u.flags.left b0 log,
   logged pr fuel attempts (context h v0 h.ks (v0 2)) a (right u) u.flags.right b1 log)

theorem both {o0 o1 : Built}
    (run : Run w (generate pr fuel attempts a u h v0 c seed) ((b0,o0),(b1,o1)) obs)
    (br : Branch s) (ks : Branch t) (lb : br.parent = context h v0 h.br (v0 1))
    (rb : ks.parent = context h v0 h.ks (v0 2)) :
    let hs := heads pr fuel attempts a u h v0 b0 b1 obs
    Includes pr fuel attempts w br (write b0 a (left u) u.flags.left) hs.1 ∧
    Includes pr fuel attempts w ks (write b1 a (right u) u.flags.right) hs.2 := by
  have truth := (OracleProgram.run_replay (generate pr fuel attempts a u h v0 c seed)).truthful
    (shared w)
  have eq := congrArg Prod.snd run
  change _ = obs at eq
  rw [eq] at truth
  unfold generate at run
  obtain ⟨i0,ls,_,leftRun,more,rfl⟩ := parts run
  obtain ⟨i1,rs,_,rightRun,ret,rfl⟩ := parts more
  obtain ⟨pair,rfl⟩ := WhirHonestLoop.done ret
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  simp only [List.append_nil] at truth ⊢
  have hl := fromLog _ _ _ _ _ _ _ _ _ _ _ leftRun _ truth (List.sublist_append_left _ _)
  have hr := fromLog _ _ _ _ _ _ _ _ _ _ _ rightRun _ truth (List.sublist_append_right _ _)
  dsimp only [heads]
  rw [hl,hr]
  constructor
  · simpa only [List.append_nil] using
      includes pr fuel attempts _ w (write b0 a (left u) u.flags.left) br lb []
  · simpa only [List.append_nil] using
      includes pr fuel attempts _ w (write b1 a (right u) u.flags.right) ks rb []
end

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeAnchor
