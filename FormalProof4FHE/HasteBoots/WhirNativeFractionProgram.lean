module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionEvents

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionProgram
open InputIndexedOracle (Input World)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGkrLayout (Chain Index Layer)
open WhirGkrExecution (Wires muTag zkTag alphaTag rhoTag)
open WhirLookupRegistration (Setup)
open WhirForkExecution (Step Series scalar)
open WhirHonestLoop (Run parts done)
noncomputable section

open WhirNativeFractionReplay (Event Replay)
open WhirNativeFractionEvents (rounds layer layers fromLayers)
open WhirGkrExecution (Draws maskFrame draws)
open WhirHonestGkrFrames (wires)
open WhirHonestChainWriter (write Flags)
variable {s : Setup} (wire : Wires s)
    {pr : Digest} {fuel : ℕ} {w : World} {a b : Input} {log : List Observation}

def first (x : K) : Event := ⟨[],muTag,x⟩
def mask (s : Setup) (x : K) : Event := ⟨maskFrame s,zkTag,x⟩
def program (ds : Draws s) := first ds.mu :: mask s ds.zk ::
  layers wire (List.finRange s.layers) ds.layers

theorem execute {ds : Draws s}
    (h : Run w (WhirGkrExecution.execute pr fuel wire a) (b,ds) log) :
    Replay pr fuel w a (program wire ds) b log := by
  unfold WhirGkrExecution.execute at h
  obtain ⟨⟨start,mu⟩,_,_,hm,h1,rfl⟩ := parts h
  obtain ⟨⟨post,zk⟩,_,_,hz,h2,rfl⟩ := parts h1
  obtain ⟨⟨last,ls⟩,_,_,run,h3,rfl⟩ := parts h2
  obtain ⟨eq,rfl⟩ := done h3
  cases eq
  simp only [program,List.append_nil]
  exact .next (by rw [show (first mu).extra = [] from rfl,List.append_nil]; exact hm)
    (.next hz (fromLayers wire _ (List.nodup_finRange _) run))

theorem layerCount (j : Index s) (l : Layer s (j.val+1)) :
    (layer wire j l).length = j.val+3 := by
  simp [layer,rounds]

theorem layersCount (js : List (Index s)) (ls : WhirGkrExecution.Layers s) :
    (layers wire js ls).length = (js.map (fun j => j.val+3)).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [layers,List.map_cons,List.flatten_cons,List.length_append,layerCount]
    rw [layers] at ih
    rw [ih,List.map_cons,List.sum_cons]

theorem fromWriter {n m r : ℕ} {c : Chain s n m}
    {mem : WhirOtp.Memory} {x : WhirHonestPointers.Plan s r} {f : Flags s}
    (h : Run w (WhirGkrExecution.execute pr fuel (wires c mem x f) a)
      (b,draws (write c mem x f)) log) :
    Replay pr fuel w a (program (wires c mem x f) (draws c)) b log :=
  execute (ds := draws (write c mem x f)) _ h

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionProgram
