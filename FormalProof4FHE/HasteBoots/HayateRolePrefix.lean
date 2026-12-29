module
public import FormalProof4FHE.HasteBoots.HayatePresentation
public import FormalProof4FHE.HasteBoots.HayateGkrPrefix
public import FormalProof4FHE.HasteBoots.HayateRole

@[expose] public section
/-!
# From the first gate checks through the reached opening

The GKR tasks are read at the actual early result. The component
that follows can depend on this result and on the GKR output. A
presentation of the opening is needed only on its branch, for the
reached stage of the transcript.
-/
namespace FormalProof4FHE.HasteBoots.HayateRolePrefix

open HayatePresentation (View)
open HayateGuide (Guide)
open HayateRole (Role Result)
open HayateGkr (Output)
open HayateStage (Stage)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

variable {P X Y : Type} {r d g j n : ℕ} {bs xs ys : List Bool}
    (v : P → Role r d g j n bs X Y xs ys)

abbrev Early := Guide (fun p => (v p).early.play)

abbrev Late := Guide (fun z : (P × X) × Output j n =>
  ((v z.1.1).late z.1.2 z.2).play)

abbrev Seen := View (fun p => (v p).play)

def linked (before : Early v) (after : Late v)
    (opening : View (fun s : Stage d r bs => s.verify))
    (width : j+1 ≤ 18) (height : n+1 ≤ 31) : Seen v := by
  let lookup := (HayateGkrPrefix.guide width height).pull (fun z : P × X =>
    ((v z.1).pool,((v z.1).registry z.2).data))
  let op := opening.pull (fun z : ((P × X) × Output j n) × Y =>
    ((v z.1.1.1).view z.1.1.2 z.1.2 z.2).stage)
  refine (View.direct before).bind _ ?_
  refine (View.direct lookup).bind _ ?_
  refine (View.direct after).bind _ ?_
  exact op.map (B := Result X Y j n) (fun z pass => ⟨z.1.1.2,z.1.2,z.2,pass⟩)

end
end FormalProof4FHE.HasteBoots.HayateRolePrefix
