module
public import FormalProof4FHE.HasteBoots.WhirHonestDraws

@[expose] public section
/-! Conditional completeness from witness memories and a group layout.
The header supplies only the prior transcript and the three size fields.
All four roots and all descriptor slots are computed here. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestHeader
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Early Clean parent seed)
open WhirHonestDraws (Draws)
open WhirHonestCompletion (Complete)
open WhirHonestStatement (Lookups)
open WhirHonestChain (Nonces)
open WhirPbsRelation (circuit)
open NativeUsizeMessage (Usize)
noncomputable section

structure Header where
  prior : List TranscriptFrame.Frame
  valid : ∀ f ∈ prior, TranscriptFrame.Valid f
  padding : Usize
  cursor : Usize
  gateCount : Usize

def Header.start (h : Header) : Parent :=
  ⟨h.prior,h.valid,h.padding,h.cursor,h.gateCount,0,0,0,0⟩

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout) (w : World)
    (c : Case) (h : Header) (a b d : Memory) (v : ℕ → K) (ns : Nonces)

def finish := parent aux l w c h.start a b d

def complete := Complete (finish aux l w c h a b d) a b d w v aux c (seed aux l w c a b d) ns

def draws := Draws (finish aux l w c h a b d) a b d w v aux c ns (seed aux l w c a b d)

theorem exact_run (early : Early l)
    (valid : WhirRadixRows.Valid (circuit c (finish aux l w c h a b d)) a
      (WhirPbsWord.memory (circuit c (finish aux l w c h a b d)) a))
    (lookup : Lookups c (finish aux l w c h a b d) a b d) :
    complete aux l w c h a b d v ns ↔ draws aux l w c h a b d v ns ∧ Clean aux l w c a b d := by
  let par := finish aux l w c h a b d
  let s := seed aux l w c a b d
  have eq := (WhirHonestCompletion.available par a b d w v aux c s ns).trans
    (WhirHonestDraws.available h.start a b d w v aux l c ns)
  constructor
  · rintro ⟨f,o,tr,gen,_⟩
    exact eq.mp (Option.ne_none_iff_exists'.mpr ⟨(f,o,tr),gen⟩)
  · intro ready
    obtain ⟨⟨f,o,tr⟩,gen⟩ := Option.ne_none_iff_exists'.mp (eq.mpr ready)
    have bound := WhirHonestParent.committed aux l w c h.start a b d early ready.2
    exact ⟨f,o,tr,gen,WhirHonestProver.accepted aux w c par a b d s v ns bound valid lookup
      f o tr gen⟩

open WhirPbsAssignment (Assignment request pads)
open WhirPbsCase (build)
open WhirPbsTransfer (Separate original)
open WhirPbsRelation (result)

variable (u : Assignment)

theorem compiled (early : Early l)
    (assigned : u.aux (WhirHonestParent.digest aux l w (build (request u)) a b d) = a)
    (sep : Separate u (finish aux l w (build (request u)) h a b d)) {mem : Memory}
    (base : WhirRadixRows.Valid (original u (finish aux l w (build (request u)) h a b d)) a mem)
    (right : u.claim.output = result u.claim)
    (lookup : Lookups (build (request u)) (finish aux l w (build (request u)) h a b d) a b d) :
    complete aux l w (build (request u)) h a b d v ns ↔
      draws aux l w (build (request u)) h a b d v ns ∧ Clean aux l w (build (request u)) a b d := by
  let par := finish aux l w (build (request u)) h a b d
  have eq : pads u par = a := by
    rw [pads,show WhirRootRegistration.root par = _ from
      WhirHonestParent.selected aux l w (build (request u)) h.start a b d early]
    exact assigned
  have old : WhirRadixRows.Valid (original u par) (pads u par) mem := by rw [eq]; exact base
  have ok := (WhirPbsTransfer.compiled u par sep old).mpr right
  unfold WhirPbsAssignment.gates at ok
  rw [eq] at ok
  exact exact_run aux l w (build (request u)) h a b d v ns early ok lookup

end
end FormalProof4FHE.HasteBoots.WhirHonestHeader
