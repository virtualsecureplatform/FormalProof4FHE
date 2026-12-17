module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskComplete
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskPublic

@[expose] public section
/-! Connect the prelude result and the fixed decoder for each recorded header. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskBound
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirForkVerifier (Wire)
open WhirHonestNativePairedWire (left right)
open WhirHonestNativeVeilReader (input)
open WhirHonestNativeRegistry (main)
open WhirStageReader (Spec Package)
open WhirLookupRegistration (Setup)
open WhirHonestNativeMaskInputs (request)
open WhirHonestNativeMaskCase (anchor)
open WhirHonestCompleteCollect (sampled)
open WhirHonestAdaptivePlan (value)
open WhirHonestStreamDesign (Request)
noncomputable section

open WhirHonestNativeMaskInputs (Prepared)

open WhirHonestNativeBoundPlan (recordHeader)
open WhirHonestNativeRoute (publicDecoder)
open WhirHonestNativeResult (Roots)
open WhirHonestNativeMaskComplete (Certified Delivered)
open WhirHonestNativeMaskPublic (PublicAt publicAt)
open WhirHonestNativeMaskStart (Started)

def Linked (parse : Input → Option WhirPbsCase.Request) (w : World) (q : Request)
    (body : Wire q.table.design.c.k) :=
  ∃ ok : q.table.ready = true, WhirHonestNativeJoint.prepared q ok w ∧
    Started w q ok body ∧ PublicAt parse w q ok

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (v : Blinding 186) (u : Blinding 25) (w : World)
    {s t' : Setup} {n m pl pk : ℕ} {bl : Spec pl 186} {dr : Spec pk 25}
    (p : Package bl dr s t' n m 11)
    (valid : WhirTableSlots.Valid (main t x y w c.lc) (2^39))
    (roots : Roots) (cursor : Fin 32265) (body : Wire 11)

local notation "F" => input v a c.profile (WhirHonestNativeMinePlan.Packet.cfg (left p a))
local notation "G" => input u a c.profile (WhirHonestNativeSwitchPacket.Packet.cfg (right p a))
local notation "B" => WhirHonestNativePairedCheck.first t x y c w p a v valid
local notation "K" => WhirHonestNativePairedCheck.second t x y c w p a u
local notation "L" => install v l
local notation "R" => install u r

local notation "U" => withHeads c d e L R a first second bs

local notation "D" => publicDecoder t x y c d e L R a first second
local notation "H" => recordHeader t x y U roots cursor w
local notation "Q" => request t x y c d e l r a first second bs v u w p valid H body
local notation "ok" => WhirHonestNativeMaskRequest.admitted t x y c d e L R a first second bs F G B K H body

def Emitted := value (WhirHonestNativeHeaders.prepare c d e L R a first second
  (value (WhirHonestNativeRecord.start (setup t x y U) (ready t x y U)) w)) w = some U

set_option maxHeartbeats 900000 in
theorem connect (issued : Emitted t x y c d e l r a first second bs v u w)
    (hit : sampled (setup t x y U) (ready t x y U) w)
    (prep : Prepared t x y c d e l r a first second bs v u w p valid H body)
    (done : Certified w Q H body) :
    Linked D w Q body := by
  obtain ⟨_,prior,boot⟩ := done
  obtain ⟨_,pre⟩ := prep
  have found := WhirHonestNativeRoute.decoded t x y c d e L R a first second bs w issued
    hit roots cursor body (anchor w Q ok) prior
  exact ⟨ok,pre,boot,publicAt D t x y c d e L R a first second bs F G B K w H body hit found⟩

def Connected := ∃ slot : WhirTableSlots.Valid (main t x y w c.lc) (2^39),
  ∀ (rs : Roots) (i : Fin 32265) (proof : Wire 11),
    Linked D w (request t x y c d e l r a first second bs v u w p slot
      (recordHeader t x y U rs i w) proof) proof

theorem all (issued : Emitted t x y c d e l r a first second bs v u w)
    (hit : sampled (setup t x y U) (ready t x y U) w)
    (given : Delivered t x y c d e l r a first second bs v u w p) :
    Connected t x y c d e l r a first second bs v u w p := by
  obtain ⟨slot,ready⟩ := given
  refine ⟨slot,fun rs i proof => ?_⟩
  obtain ⟨_,prep,_,done,_⟩ := ready (recordHeader t x y U rs i w) proof
  exact connect t x y c d e l r a first second bs v u w p slot rs i proof issued hit prep done
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskBound
