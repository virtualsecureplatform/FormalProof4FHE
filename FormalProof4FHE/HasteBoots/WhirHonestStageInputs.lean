module
public import FormalProof4FHE.HasteBoots.WhirHonestPointers

@[expose] public section
/-! Generate the lookup claims and the deep evaluations from the same
rows as the histogram. Keep the public two-point criterion separate
from the construction using a particular polynomial tail. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStageInputs
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open NativeRootMessage (Digest)
open WhirHonestPointers (Plan input Routed top)
open WhirHonestPayload (Source Consistent)
open WhirHonestStageFrames (Bytes bytes)
open WhirStageReader (Branch Spec pre read)
open WhirHonestEntries (Honest)
open WhirHonestDeep (Compatible deep)
open WhirJointSource (up)
open WhirJointList (Bundle)
noncomputable section

variable {s : Setup} {n m r : ℕ} {c : Chain s n m} {d : Data s} {cfg : Spec d.shape.extra r}
    (x : Plan s r) (a : Memory) (b : Branch c d cfg) (pr : Digest)

def Frames :=
  ∃ (src : Source cfg.book) (gamma : K) (part : Bytes cfg pr),
    src.v = x.v ∧ Consistent cfg.book src a gamma ∧
    cfg.gamma (pre cfg b.payload) = gamma ∧
    pre cfg b.payload = bytes cfg pr src a gamma part

structure Prepared : Prop where
  desc : x.desc = WhirGkrBooks.schema d
  layout : Routed x b
  evals : ∃ flags, c.stage.top.evals = top x a c.stage.draws flags
  frames : Frames x a b pr

def Generated :=
  let y := read cfg pr (pre cfg b.payload)
  Prepared x a b pr ∧ ∃ z : Bundle r, y.deep = deep 18 y.alpha x.v z

theorem claims (h : Frames x a b pr) :
    let y := read cfg pr (pre cfg b.payload)
    ∀ i j, WhirJointWeights.actual 18 y.pkt.weights (up x.v i) j = (y.pkt.claims i j).read a := by
  obtain ⟨src,gamma,part,rows,ok,challenge,wire⟩ := h
  rw [wire] at challenge
  dsimp only
  rw [wire,← rows]
  exact WhirHonestStageFrames.claims cfg pr src a gamma part ok challenge

theorem attach (h : Prepared x a b pr) (z : Bundle r)
    (evals : let y := read cfg pr (pre cfg b.payload)
             ∀ i l, WhirCosetEvaluation.value 18 (up x.v i) (y.alpha l) +
               (y.alpha l)^(2^18) * (z i).eval (y.alpha l) = y.deep i l) :
    Honest (input x) a b pr := by
  obtain ⟨flags,eq⟩ := h.evals
  exact ⟨x.v,z,WhirHonestPointers.matchesInput x b h.desc h.layout,
    ⟨flags,eq.trans (WhirHonestPointers.computed x b h.desc h.layout a flags)⟩,
    claims x a b pr h.frames,evals⟩

theorem generated (h : Generated x a b pr) : Honest (input x) a b pr := by
  obtain ⟨ready,z,eq⟩ := h
  apply attach x a b pr ready z
  dsimp only
  intro i l
  rw [eq]
  exact WhirHonestDeep.computed _ _ _ _ _ _

theorem compatible (h : Prepared x a b pr)
    (ok : let y := read cfg pr (pre cfg b.payload)
          ∀ i, Compatible 18 (up x.v i) y.alpha (y.deep i)) :
    Honest (input x) a b pr := by
  let y := read cfg pr (pre cfg b.payload)
  exact attach x a b pr h (fun i => WhirHonestDeep.line 18 (up x.v i) y.alpha (y.deep i))
    (fun i => WhirHonestDeep.interpolate _ _ _ _ (ok i))

open InputIndexedOracle NativeTranscript
open WhirStageReader (gpSize bpSize)
open WhirHonestStageFrames (first second)

theorem fromSampled (src : Source cfg.book) (gamma : K)
    {w : World} {log : List Observation}
    (run : WhirStageReader.Sampled cfg b.payload pr w log)
    (rows : src.v = x.v) (ok : Consistent cfg.book src a gamma)
    (challenge : cfg.gamma (pre cfg b.payload) = gamma)
    (data : b.payload.values = WhirHonestPayload.values cfg.book src a)
    (missing : b.payload.cross = WhirHonestPayload.cross cfg.book src a gamma) :
    Frames x a b pr := by
  obtain ⟨_,back,cut,len⟩ := WhirStageReader.frameCuts cfg b.payload run
  let part : Bytes cfg pr := ⟨b.payload.head,b.payload.out.gamma.1.drop (gpSize cfg),
    (pre cfg b.payload).drop (bpSize cfg pr),b.payload.headLen,by rw [List.length_drop,len]; omega⟩
  refine ⟨src,gamma,part,rows,ok,challenge,?_⟩
  have short : gpSize cfg ≤ b.payload.out.gamma.1.length := by omega
  have le : gpSize cfg ≤ bpSize cfg pr := by unfold bpSize; omega
  have eq := congrArg (List.take (gpSize cfg)) cut
  rw [List.take_take,min_eq_left le,back,List.take_append_of_le_length short,data] at eq
  have mid : first cfg pr src a part ++ part.receipt = b.payload.out.gamma.1 := by
    unfold first
    change b.payload.head ++ _ ++ b.payload.out.gamma.1.drop (gpSize cfg) = _
    rw [eq,List.take_append_drop]
  rw [WhirHonestStageFrames.bytes,second,mid,← missing,← cut]
  exact (List.take_append_drop _ _).symm

structure Prover (s : Setup) (r : ℕ) where
  plan : Plan s r
  tails : Bundle r

def Issued (u : Prover s r) (mem : Memory) (stage : Branch c d cfg) (digest : Digest) :=
  let y := read cfg digest (pre cfg stage.payload)
  Prepared u.plan mem stage digest ∧ y.deep = deep 18 y.alpha u.plan.v u.tails

theorem issued (u : Prover s r) (h : Issued u a b pr) : Honest (input u.plan) a b pr :=
  generated u.plan a b pr ⟨h.1,u.tails,h.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStageInputs
