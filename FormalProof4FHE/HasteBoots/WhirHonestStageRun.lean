module
public import FormalProof4FHE.HasteBoots.WhirHonestStageReplay
public import FormalProof4FHE.HasteBoots.WhirHonestRetryProver

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestStageRun
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open NativeRootMessage (Digest)
open WhirStageReader (Spec Branch lift pre read check)
open WhirHonestStageInputs (Prover Issued)
open WhirHonestPayload (Source Consistent values cross)
open WhirHonestEntries (physicalTables)
open WhirHonestStageFrames (Bytes bytes)
open WhirGkrTree (leaf Nonzero)
open WhirHonestPointers (Routed top)
open InputIndexedOracle NativeTranscript
open WhirStageReader (Message gpSize bpSize)
open WhirHonestStageFrames (first second)
open WhirHonestStageSampler (Plan generate)
open WhirHonestLoop (Run)
noncomputable section


variable {p r : ℕ} (cfg : Spec p r) (pr : Digest) (fuel : ℕ) (a : Memory) (s : Plan cfg)
    {w : World} {log : List Observation} {msg : Message cfg}

theorem framing (run : Run w (generate cfg pr fuel a s) msg log) :
    ∃ part : Bytes cfg pr, msg.values = values cfg.book s.src a ∧
      msg.cross = cross cfg.book s.src a msg.out.gamma.2 ∧
      pre cfg msg = bytes cfg pr s.src a msg.out.gamma.2 part := by
  have written := ((WhirHonestStageSampler.exact_run cfg pr fuel a s).mp run).1
  have data : msg.values = values cfg.book s.src a :=
    congrArg (fun m : Message cfg => m.values) written
  have missing : msg.cross = cross cfg.book s.src a msg.out.gamma.2 :=
    congrArg (fun m : Message cfg => m.cross) written
  have sampled : WhirStageReader.Sampled cfg msg pr w log :=
    ⟨fuel,WhirHonestStageSampler.passed cfg pr fuel a s run⟩
  obtain ⟨_,back,cut,len⟩ := WhirStageReader.frameCuts cfg msg sampled
  let part : Bytes cfg pr := ⟨msg.head,msg.out.gamma.1.drop (gpSize cfg),
    (pre cfg msg).drop (bpSize cfg pr),msg.headLen,by rw [List.length_drop,len]; omega⟩
  refine ⟨part,data,missing,?_⟩
  have short : gpSize cfg ≤ msg.out.gamma.1.length := by omega
  have le : gpSize cfg ≤ bpSize cfg pr := by unfold bpSize; omega
  have eq := congrArg (List.take (gpSize cfg)) cut
  rw [List.take_take,min_eq_left le,back,List.take_append_of_le_length short,data] at eq
  have mid : first cfg pr s.src a part ++ part.receipt = msg.out.gamma.1 := by
    unfold first
    change msg.head ++ _ ++ msg.out.gamma.1.drop (gpSize cfg) = _
    rw [eq,List.take_append_drop]
  rw [WhirHonestStageFrames.bytes,second,mid,← missing,← cut]
  exact (List.take_append_drop _ _).symm

variable {st : Setup} {n m : ℕ} {c : Chain st n m} {d : Data st}
    {spec : Spec d.shape.extra r} (b : Branch c d spec) (u : Prover st r)

structure Emitted (world : World) (obs : List Observation) : Prop where
  sampled : ∃ (plan : Plan spec) (trace : List Observation),
    Run world (generate spec pr fuel a plan) b.payload trace ∧ trace.Sublist obs ∧
    plan.src.v = u.plan.v ∧ Consistent spec.book plan.src a b.payload.out.gamma.2
  reads : WhirHonestStageReplay.Reads spec pr fuel obs (pre spec b.payload)

variable {obs : List Observation}

theorem draws (h : Emitted pr fuel a b u w obs)
    (agree : ObservationReplay.Agrees (WhirSharedMachine.shared w) obs) :
    WhirStageAudit.Draws pr fuel spec b.payload w obs := by
  obtain ⟨plan,_,run,sub,_⟩ := h.sampled
  exact WhirHonestStageReplay.draws spec pr fuel obs a plan run sub agree h.reads

theorem frames (h : Emitted pr fuel a b u w obs)
    (agree : ObservationReplay.Agrees (WhirSharedMachine.shared w) obs) :
    WhirHonestStageArithmetic.Frames a b pr u := by
  obtain ⟨plan,_,run,_,v,ok⟩ := h.sampled
  obtain ⟨part,data,missing,wire⟩ := framing spec pr fuel a plan run
  exact ⟨plan.src,part,v,ok,data,missing,(draws pr fuel a b u h agree).2.1,wire⟩

theorem mask (h : Emitted pr fuel a b u w obs) :
    b.payload.rhs = WhirOtp.eval a (check spec b.payload).ts := by
  obtain ⟨plan,_,run,_⟩ := h.sampled
  exact WhirHonestStageSampler.mask spec pr fuel a plan run

theorem residual (h : Emitted pr fuel a b u w obs)
    (agree : ObservationReplay.Agrees (WhirSharedMachine.shared w) obs) :
    let y := read spec pr (pre spec b.payload)
    WhirOtp.residual a
      (WhirOtp.wire y.offset y.beta (WhirStageWire.terms y) b.payload.out.fold.xs)
      b.payload.rhs = 0 := by
  obtain ⟨passed,gamma,beta⟩ := draws pr fuel a b u h agree
  have pkt := (WhirStageReader.parsed spec b.payload
    (pr := pr) (u := w) (log := obs) ⟨fuel,passed⟩ gamma).2
  have eq := WhirStageAllocation.matching spec.book spec.alloc spec.off spec.cap
    b.payload.values b.payload.cross b.payload.out.gamma.2 b.payload.out.beta.2
    b.payload.out.fold.xs b.payload.rhs (read spec pr (pre spec b.payload)) rfl pkt beta
  dsimp only
  rw [← eq, WhirOtp.recorded]
  change WhirOtp.Check a (check spec b.payload).ts b.payload.rhs
  intro i
  exact (WhirOtp.coordinates a _ i).symm.trans
    (congrArg (fun z => WhirGoldFour.basis.equivFun z i) (mask pr fuel a b u h).symm)

open WhirHonestStageArithmetic (leaves)

structure Written (world : World) (history : List Observation) : Prop where
  desc : u.plan.desc = WhirGkrBooks.schema d
  layout : Routed u.plan b
  emitted : Emitted pr fuel a b u world history
  deep : let y := read spec pr (pre spec b.payload)
         y.deep = WhirHonestDeep.deep 18 y.alpha u.plan.v u.tails
  bank : d.bank.masked = WhirHonestPhysical.bank a b u.plan.v
  evals : ∃ flags, c.stage.top.evals = top u.plan a c.stage.draws flags
  fractions : ∀ i, WhirHonestFractionWords.Written i c a
  levels : WhirHonestLevels.Written c a (leaves b u)

theorem written (h : Written pr fuel a b u w obs)
    (agree : ObservationReplay.Agrees (WhirSharedMachine.shared w) obs) :
    WhirHonestStageArithmetic.Written a b pr u :=
  ⟨h.desc,h.layout,frames pr fuel a b u h.emitted agree,h.deep,h.bank,h.evals,
    h.fractions,h.levels,mask pr fuel a b u h.emitted⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStageRun
