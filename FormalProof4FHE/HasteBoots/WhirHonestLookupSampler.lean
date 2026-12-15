module
public import FormalProof4FHE.HasteBoots.WhirHonestGkrSampler

@[expose] public section
/-! Derive the table draws from the child transcript before constructing
the top frame. This fixes the actual input to the GKR sampler. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLookupSampler
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Draws)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags write header)
open WhirHonestGkrFrames (wires)
open WhirForkExecution (Check next Passed)
open WhirHonestLoop (Run parts)
open WhirDeltaParent (Parent child)
open WhirDeltaExecution (beginChild)
open WhirLookupTop (frame)
open WhirLookupRetry (challenges)
open WhirLookupLayout (rows)
open WhirGkrExecution (execute draws)
open WhirSharedMachine (shared)
noncomputable section

variable {s : Setup} {n m r : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (p : Parent) (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)

def start (ds : Draws s) : Chain s n m :=
  { c with stage := {c.stage with draws := ds, delta := 0} }

def prepare : Check (Input × Chain s n m) :=
  next (beginChild pr p) fun t =>
  next (challenges pr fuel attempts _ (rows s.keys) t.input) fun ds =>
  let b := start c ds.2
  WhirHonestGkrSampler.generate pr fuel b a x f (ds.1 ++ frame (header b a x f))

variable {w : World} {obs : List Observation} {mid : Input} {d : Chain s n m}

theorem passed {A : Type} {prog : Check A} {v : A} (h : Run w prog v obs) :
    Passed w obs prog v := by
  unfold Run at h
  rw [Passed,h]
  exact ⟨rfl,List.Sublist.refl _⟩

theorem recorded (h : Run w (prepare pr fuel attempts p c a x f) (mid,d) obs) :
    let b := write d a x f
    ∃ first l0 l1 l2, Run w (beginChild pr p) (child pr p w) l0 ∧
      Run w (challenges pr fuel attempts _ (rows s.keys) (child pr p w).input)
        (first,b.stage.draws) l1 ∧
      Run w (execute pr fuel (wires d a x f) (first ++ frame b.stage.top)) (mid,draws b) l2 ∧
      (first ++ frame b.stage.top) <+: mid ∧ obs = l0 ++ (l1 ++ l2) := by
  intro b
  unfold prepare at h
  obtain ⟨t,l0,_,ht,h1,rfl⟩ := parts h
  obtain ⟨⟨first,ds⟩,l1,l2,hd,hg,rfl⟩ := parts h1
  have init := (passed ht).1
  simp only [beginChild,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil] at init
  have eq : t = child pr p w := Option.some.inj (init.symm.trans (WhirDeltaParent.actual _ _ _))
  subst t
  have stage := WhirHonestGkrSampler.stage pr fuel (start c ds) a x f hg
  have tables : ds = b.stage.draws := congrArg WhirTopCircuit.Stage.draws stage
  have top : header (start c ds) a x f = b.stage.top := by
    change header _ _ _ _ = header d a x f
    unfold header WhirHonestChainWriter.product WhirHonestChainWriter.initial
    rw [stage]
  have run := WhirHonestGkrSampler.replay pr fuel (start c ds) a x f hg
  have sub := WhirHonestGkrSampler.extends_input pr fuel (start c ds) a x f hg
  rw [top] at run sub
  exact ⟨first,l0,l1,l2,ht,by rw [← tables]; exact hd,run,sub,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestLookupSampler
