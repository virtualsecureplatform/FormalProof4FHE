module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTraffic
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSchedule
open InputIndexedOracle (Input World bytes)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirHonestNativeReplies (bytesOf)
noncomputable section
open WhirNativeFractionMeter (Log start starts input absorbed rate blocks answers Allowed Valid Traffic)
open WhirNativeFractionReplay (Event Replay)
open WhirNativeFractionBounds (fixedBytes after finish)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots)
open WhirGkrLayout (Index Layer)
open WhirGkrExecution (Wires Draws muTag zkTag alphaTag rhoTag masksTag polyTag childTag)
open WhirGateWire (ordinal)
open WhirNativeFractionProgram (program first mask)
open WhirNativeFractionEvents (layer layers alpha rounds fold)
open WhirGkrSchedule (polySize childSize)

abbrev Size := ℕ × ℕ

def size (ev : Event) : Size := (ev.extra.length,ev.tag.length)
def advance (pos : ℕ) (e : Size) := pos + e.1 + 2*e.2 + 1296

def last : ℕ → List Size → ℕ
  | pos, [] => pos
  | pos, x::xs => last (advance pos x) xs

def bytesIn : ℕ → List Size → ℕ
  | _, [] => 0
  | pos, x::xs => pos + x.1 + x.2 + 1233 + bytesIn (advance pos x) xs

theorem lengths (pos : ℕ) (xs : List Event) :
    finish pos xs = last pos (xs.map size) ∧ fixedBytes pos xs = bytesIn pos (xs.map size) := by
  induction xs generalizing pos with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [finish,fixedBytes,List.map_cons,last,bytesIn]
    exact ⟨(ih (after pos x)).1,congrArg (_ + ·) (ih (after pos x)).2⟩

def polys (j : ℕ) : List Size := List.ofFn fun i : Fin (j+1) =>
  (17 + 26 + ((ordinal (j+1)).length + (ordinal i.val).length + 132), 22)

def step (k j : ℕ) : List Size :=
  (0,27) :: (polys j ++ [(17+29+((ordinal (j+1)).length+(ordinal k).length+k*132),23)])

def schedule (n k off : ℕ) : List Size :=
  (0,23) :: (17+36+(ordinal off).length,32) ::
    ((List.finRange n).map (fun j => step k j.val)).flatten

variable {s : Setup} (wire : Wires s)

theorem layerSizes (j : Index s) (l : Layer s (j.val+1)) :
    (layer wire j l).map size = step (slots s.keys) j.val := by
  simp only [layer,alpha,rounds,fold,step,polys,List.map_cons,List.map_append,List.map_nil,
    List.map_ofFn,Function.comp_def,size,WhirGkrSchedule.poly,WhirGkrSchedule.children,
    polySize,childSize,List.length_nil,show alphaTag.length = 27 by decide +kernel,
    show muTag.length = 23 by decide +kernel,show rhoTag.length = 22 by decide +kernel,
    show polyTag.length = 26 by decide +kernel,show childTag.length = 29 by decide +kernel]

theorem sizes (ds : Draws s) :
    (program wire ds).map size =
      schedule s.layers (slots s.keys) (s.off + WhirLookupLayout.length s.keys + 4) := by
  simp only [program,first,mask,layers,List.map_cons,List.map_flatten,List.map_map,
    Function.comp_def,layerSizes,schedule,size,WhirGkrExecution.maskFrame,
    List.length_nil,TranscriptFrame.encode_length,show muTag.length = 23 by decide +kernel,
    show zkTag.length = 32 by decide +kernel,show masksTag.length = 36 by decide +kernel]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSchedule
