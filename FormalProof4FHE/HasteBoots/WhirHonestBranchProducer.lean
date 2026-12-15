module
public import FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter

@[expose] public section
/-! Produce a chain and the weights consumed by the next lookup phase.
The terminal frame is computed from the source plan before delta. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBranchProducer
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup verify)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags write)
open WhirHonestDeltaSampler (generate branch completed)
open WhirHonestLookupReplay (reg)
open WhirHonestTerminalWriter (suffix)
open WhirHonestGkrFrames (wires)
open WhirTerminalWire (Message)
open WhirHonestLoop (Run parts done pure_run)
open WhirDeltaParent (Parent)
open WhirDeltaExecution (Built)
open WhirLookupWeights (build)
open WhirForkExecution (Check next)
noncomputable section

variable {s : Setup} {n m r : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (p : Parent) (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)
    (d : Data s) (msg : Message d)

def install (b : Chain s n m) (z : K) : Chain s n m :=
  {b with stage := {b.stage with delta := z}}

theorem written (b : Chain s n m) (z : K) :
    write (install b z) a x f = completed a x f b z := by
  have eq : WhirHonestChainWriter.layer (install b z) a x f =
      WhirHonestChainWriter.layer b a x f := by
    funext j
    rcases j with ⟨_|i,h⟩ <;> rfl
  exact congrArg (fun ls => {completed a x f b z with layers := ls}) eq

theorem terminal (b : Chain s n m) (z : K) :
    suffix a x d msg (install b z) = suffix a x d msg b := by
  have eq (k : ℕ) (le : k ≤ s.layers) :
      WhirGkrTerminal.coordinates (install b z) k le = WhirGkrTerminal.coordinates b k le := by
    cases k <;> rfl
  apply congrArg (WhirHonestTerminalWriter.send d msg)
  funext i l
  simp only [WhirHonestTerminalWriter.masked,WhirLiftSource.original,
    WhirGkrTerminal.q,WhirGkrTerminal.point,eq]

def produce : Check (Chain s n m × Built) :=
  next (generate pr fuel attempts p c a x f (suffix a x d msg)) fun out =>
  let registration := reg (completed a x f out.1 out.2)
  next (.pure (build registration)) fun v =>
  .pure (some (install out.1 out.2,registration,v))

def packet (b : Chain s n m) := branch pr fuel p a x f (suffix a x d msg) b

theorem same_packet (b : Chain s n m) (z : K) :
    packet pr fuel p a x f d msg (install b z) = packet pr fuel p a x f d msg b := by
  have eq : wires (install b z) a x f = wires b a x f := by
    funext j
    rw [wires,written]
    rfl
  unfold packet branch WhirHonestDeltaSampler.session
  rw [eq,terminal,written]
  rfl

variable {w : World} {obs : List Observation} {b : Chain s n m} {out : Built}

theorem exact_run :
    Run w (produce pr fuel attempts p c a x f d msg) (b,out) obs ↔
      ∃ base z v, Run w (generate pr fuel attempts p c a x f (suffix a x d msg)) (base,z) obs ∧
        build (reg (completed a x f base z)) = some v ∧
        b = install base z ∧ out = (reg (completed a x f base z),v) := by
  unfold produce
  constructor
  · intro h
    obtain ⟨⟨base,z⟩,_,_,run,h1,rfl⟩ := parts h
    obtain ⟨v,_,_,hb,h2,rfl⟩ := parts h1
    change (build (reg (completed a x f base z)),[]) = (some v,_) at hb
    obtain ⟨eq,rfl⟩ := Prod.mk.inj hb
    obtain ⟨e,rfl⟩ := done h2
    cases e
    rw [List.append_nil,List.append_nil]
    exact ⟨base,z,v,run,eq,rfl,rfl⟩
  · rintro ⟨base,z,v,run,eq,rfl,rfl⟩
    rw [← List.append_nil obs,← List.append_nil ([] : List Observation)]
    refine WhirHonestLoop.join run (WhirHonestLoop.join (a := v) ?_ (pure_run _ _))
    change Run w (.pure (build (reg (completed a x f base z)))) v []
    rw [eq]
    exact pure_run _ _

theorem success :
    (∃ result, Run w (produce pr fuel attempts p c a x f d msg) result obs) ↔
      ∃ result, Run w (generate pr fuel attempts p c a x f (suffix a x d msg)) result obs := by
  constructor
  · rintro ⟨⟨_,_⟩,h⟩
    obtain ⟨_,_,_,ok,_⟩ := (exact_run pr fuel attempts p c a x f d msg).mp h
    exact ⟨_,ok⟩
  · rintro ⟨⟨base,z⟩,run⟩
    obtain ⟨v,ok⟩ := WhirHonestLookupReplay.weights pr fuel attempts p c a x f _ run
    exact ⟨(_,_),(exact_run pr fuel attempts p c a x f d msg).mpr ⟨base,z,v,run,ok,rfl,rfl⟩⟩

theorem replay (h : Run w (produce pr fuel attempts p c a x f d msg) (b,out) obs) :
    Run w (verify s pr fuel attempts (packet pr fuel p a x f d msg b)) out obs := by
  obtain ⟨base,z,_,run,eq,rfl,rfl⟩ := (exact_run pr fuel attempts p c a x f d msg).mp h
  rw [same_packet]
  exact WhirHonestLookupReplay.replay pr fuel attempts p c a x f _ run eq

theorem aligned (h : Run w (produce pr fuel attempts p c a x f d msg) (b,out) obs)
    {data : Data s} {wire : Message data}
    (eq : WhirHonestDeltaSampler.session a x f (suffix a x d msg) b =
      WhirTerminalWire.session data wire) (log : List Observation) (res : Built) :
    WhirTerminalWire.Aligned data wire pr fuel attempts w log
      (packet pr fuel p a x f d msg b) res (write b a x f) := by
  obtain ⟨base,z,_,run,_,rfl,rfl⟩ := (exact_run pr fuel attempts p c a x f d msg).mp h
  have same : wires (install base z) a x f = wires base a x f := by
    funext j
    rw [wires,written]
    rfl
  unfold WhirHonestDeltaSampler.session at eq
  rw [same,terminal] at eq
  rw [same_packet,written]
  exact WhirHonestLookupReplay.aligned pr fuel attempts p c a x f _ run eq log res

end
end FormalProof4FHE.HasteBoots.WhirHonestBranchProducer
