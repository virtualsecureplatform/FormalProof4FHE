module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyReplaced

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyReplay

open InputIndexedOracle NativeTranscript
open WhirHonestStreamProfile (Profile profile)
open WhirHonestParentChecked (accepted initial decodeAccepted)
open WhirHonestParentReplay (respond)
open WhirHonestParentPrice (bound)
open WhirHonestNativeMaskRows (rows)
open WhirHonestNativeMaskPublic (Supported stage)
open WhirHonestNativeMaskBound (Linked)
open WhirHonestNativeMaskCase (anchor)
open WhirHonestNativeMaskStart (wire)
open WhirHonestAdaptivePlan (value)
open WhirHonestStreamDesign (Request)
open WhirForkVerifier (Wire)
open WhirAuxFork (Parent)
noncomputable section

variable (parse : Input → Option WhirPbsCase.Request) (w : World) (q : Request)
    (p : Profile) (fuel : ℕ) (z : Parent) (f : Wire p.k)
    (s : Parent → WhirLiftTerminal.Stage p.br p.ks p.n p.m p.k)

def Responded :=
  let _ := p.nz
  ∃ v, value (respond p.pow18 p.d (rows p.ctx s) bound fuel z f) w = some v

theorem response (pre : value (initial p fuel q) w = some (z,f))
    (pub : Supported parse p z q.table.design.claim s)
    (yes : accepted p parse fuel q w) : Responded w p fuel z f s := by
  let _ := p.nz
  obtain ⟨e,found,_,eq⟩ := pub
  obtain ⟨a,b,d,hit,read,_,i,o,pass,_⟩ := decodeAccepted p parse fuel q w yes
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (pre.symm.trans hit))
  cases Option.some.inj (found.symm.trans read)
  have same := WhirHonestParentReplay.same p.pow18 p.d _ _ bound fuel z f eq
  rw [same] at pass
  exact ⟨_,pass⟩

variable (body : Wire q.table.design.c.k)
local notation "B" => q.table.design.c

def ReadAt (ok : q.table.ready = true) :=
  Responded w (profile B) (B).fuel (anchor w q ok) (wire w q ok body) (stage w q ok)

theorem readAt (link : Linked parse w q body) (ok : q.table.ready = true)
    (yes : accepted (profile B) parse (B).fuel q w) :
    ReadAt w q body ok := by
  obtain ⟨_,_,pre,pub⟩ := link
  exact response parse w q (profile B) (B).fuel (anchor w q ok) (wire w q ok body)
    (stage w q ok) pre.1 pub yes

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyReplay
