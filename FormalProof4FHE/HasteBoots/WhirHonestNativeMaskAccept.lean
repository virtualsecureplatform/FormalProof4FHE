module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskBound

@[expose] public section
/-! Reduce checked acceptance to a bounded response for the populated arithmetic. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAccept
open InputIndexedOracle NativeTranscript
open WhirHonestStreamProfile (Profile profile)
open WhirHonestParentChecked (accepted initial)
open WhirHonestParentReplay (respond)
open WhirHonestParentPrice (bound)
open WhirHonestNativeMaskRows (rows)
open WhirHonestNativeMaskPublic (Supported stage)
open WhirHonestNativeMaskBound (Linked)
open WhirHonestNativeMaskCase (anchor)
open WhirHonestNativeMaskStart (wire)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestCompleteResponse (budget)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamPrice (cap)
open WhirForkVerifier (Wire)
open WhirAuxFork (Parent)
noncomputable section

variable (parse : Input → Option WhirPbsCase.Request) (w : World) (q : Request)
    (p : Profile) (fuel : ℕ) (z : Parent) (f : Wire p.k)
    (s : Parent → WhirLiftTerminal.Stage p.br p.ks p.n p.m p.k)

def Answer :=
  let _ := p.nz
  let run := respond p.pow18 p.d (rows p.ctx s) bound fuel z f
  ∃ o, value run w = some (z,f,o) ∧ cost run w ≤ budget fuel p.k

theorem finish (pre : value (initial p fuel q) w = some (z,f) ∧
    cost (initial p fuel q) w + budget fuel p.k ≤ cap)
    (pub : Supported parse p z q.table.design.claim s)
    (yes : Answer w p fuel z f s) : accepted p parse fuel q w := by
  let _ := p.nz
  obtain ⟨e,found,claim,eq⟩ := pub
  obtain ⟨o,out,le⟩ := yes
  have same := WhirHonestParentReplay.same p.pow18 p.d _ _ bound fuel z f eq
  rw [← same] at out le
  exact WhirHonestCompleteCap.checked p parse fuel q w z f o e pre.1 found claim out
    ((Nat.add_le_add_left le _).trans pre.2)

variable (body : Wire q.table.design.c.k)
local notation "B" => q.table.design.c

def Answered (ok : q.table.ready = true) :=
  Answer w (profile B) (B).fuel (anchor w q ok) (wire w q ok body) (stage w q ok)

theorem accept (link : Linked parse w q body) (ok : q.table.ready = true)
    (yes : Answered w q body ok) : accepted (profile B) parse (B).fuel q w := by
  obtain ⟨_,_,pre,pub⟩ := link
  exact finish parse w q (profile B) (B).fuel (anchor w q ok) (wire w q ok body)
    (stage w q ok) pre pub yes
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAccept
