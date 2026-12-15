module
public import FormalProof4FHE.HasteBoots.WhirHonestLookupSampler
public import FormalProof4FHE.HasteBoots.WhirPreludeAudit

@[expose] public section
/-! Finish a generated lookup branch by writing the terminal suffix
and requesting delta. The callback sees the sampled chain before delta. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDeltaSampler
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup Branch)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags write)
open WhirHonestGkrFrames (wires)
open WhirForkExecution (Check next scalar)
open WhirHonestLoop (Run parts done pure_run)
open WhirDeltaParent (Parent child deltaTag)
open WhirDeltaExecution (beginChild)
open WhirLookupTop (frame)
open WhirLookupRetry (challenges)
open WhirLookupLayout (rows)
open WhirGkrExecution (execute draws)
open WhirGkrLink (Session segment)
open WhirHonestLookupSampler (prepare)
noncomputable section

variable {s : Setup} {n m r : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (p : Parent) (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)
    (suffix : Chain s n m → Input)

def generate : Check (Chain s n m × K) :=
  next (prepare pr fuel attempts p c a x f) fun mid =>
  next (scalar pr fuel deltaTag (mid.1 ++ suffix mid.2)) fun z =>
  .pure (some (mid.2,z.2))

def session (d : Chain s n m) : Session s :=
  ⟨wires d a x f,fun _ _ _ => .pure (some (suffix d))⟩

def branch (d : Chain s n m) : Branch s :=
  ⟨p,(write d a x f).stage.top,segment pr fuel (session a x f suffix d)⟩

def completed (d : Chain s n m) (z : K) : Chain s n m :=
  let b := write d a x f
  {b with stage := {b.stage with delta := z}}

variable {w : World} {obs : List Observation} {d : Chain s n m} {z : K}

theorem recorded (h : Run w (generate pr fuel attempts p c a x f suffix) (d,z) obs) :
    let b := completed a x f d z
    ∃ first mid post l0 l1 l2 l3,
      Run w (beginChild pr p) (child pr p w) l0 ∧
      Run w (challenges pr fuel attempts _ (rows s.keys) (child pr p w).input)
        (first,b.stage.draws) l1 ∧
      Run w (execute pr fuel (wires d a x f) (first ++ frame b.stage.top)) (mid,draws b) l2 ∧
      (first ++ frame b.stage.top) <+: mid ∧
      Run w (scalar pr fuel deltaTag (mid ++ suffix d)) (post,z) l3 ∧
      obs = (l0 ++ (l1 ++ l2)) ++ (l3 ++ []) := by
  unfold generate at h
  obtain ⟨⟨mid,b⟩,_,_,hp,h1,rfl⟩ := parts h
  obtain ⟨⟨post,v⟩,l3,_,hz,h2,rfl⟩ := parts h1
  obtain ⟨eq,rfl⟩ := done h2
  cases eq
  obtain ⟨first,l0,l1,l2,hc,hd,hg,sub,rfl⟩ :=
    WhirHonestLookupSampler.recorded pr fuel attempts p c a x f hp
  exact ⟨first,mid,post,l0,l1,l2,l3,hc,hd,hg,sub,hz,rfl⟩

theorem layers {pre mid : Input} (ds : WhirLookupRegistration.Draws s)
    (h : Run w (execute pr fuel (wires d a x f) pre) (mid,draws (write d a x f)) obs) :
    Run w (segment pr fuel (session a x f suffix d) pre ds)
      (mid.drop pre.length ++ suffix d) obs := by
  rw [WhirGkrLink.segment,← List.append_nil obs,← List.append_nil ([] : List Observation)]
  exact WhirHonestLoop.join h (WhirHonestLoop.join (pure_run _ _) (pure_run _ _))

theorem inspect (h : Run w (generate pr fuel attempts p c a x f suffix) (d,z) obs) :
    Run w (WhirPreludeAudit.inspect pr fuel attempts (branch pr fuel p a x f suffix d)
      (session a x f suffix d)) (WhirGkrLink.inputs (completed a x f d z)) obs := by
  obtain ⟨_,_,_,_,_,_,l3,hc,hd,hg,_,hz,rfl⟩ :=
    recorded pr fuel attempts p c a x f suffix h
  simp only [List.append_assoc]
  rw [← List.nil_append (l3 ++ [])]
  unfold WhirPreludeAudit.inspect
  exact WhirHonestLoop.join hc (WhirHonestLoop.join hd (WhirHonestLoop.join hg
    (WhirHonestLoop.join (pure_run _ _) (WhirHonestLoop.join hz (pure_run _ _)))))

end
end FormalProof4FHE.HasteBoots.WhirHonestDeltaSampler
