module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAligned
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRule
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteResponse

@[expose] public section
/-! Feed the aligned stage to the checked public decoder. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskPublic
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirHonestCompleteCollect (chosen sampled)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeMaskStage (Init put)
open WhirHonestNativeDispatch (fill)
open WhirHonestStreamProfile (profile)
open WhirTableInput (Side)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
open WhirHonestNativeMaskRequest (configured send admitted)
open WhirHonestNativeHeaders (updated)
open WhirHonestNativeMaskAtRoot (original current)
open WhirHonestNativeMaskCase (anchor)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (fixed)
open WhirHonestStreamDesign (Request)
open WhirHonestParentRegistry (Entry data)
open WhirHonestParentReplay (agrees)
open WhirHonestNativeSelection (forRequest)
open WhirHonestDecoderCase (specialize)
open WhirFixedAssignment (assignment)
open WhirPbsAssignment (request)
open WhirAuxFork (key)
noncomputable section

variable (parse : Input → Option WhirPbsCase.Request)

def stage (w : World) (r : Request) (ok : r.table.ready = true) :
    WhirAuxFork.Parent → WhirHonestNativeMaskStages.DataAt r ok :=
  WhirHonestNativeMaskAtRoot.installedStage w (fixed (base r ok)) (chosen r ok w)
    r.advice.aux r.layout

def Supported (p : WhirHonestStreamProfile.Profile) (z : WhirAuxFork.Parent)
    (x : WhirPbsRelation.Claim)
    (s : WhirAuxFork.Parent → WhirLiftTerminal.Stage p.br p.ks p.n p.m p.k) :=
  ∃ e : Entry p, WhirHonestParentSubmission.read p parse z = some e ∧ e.request.claim = x ∧
    agrees (data e) (WhirHonestNativeMaskRows.rows p.ctx s) z

section
variable (w : World) (u : WhirFixedAssignment.Fixed) (j : WhirHonestQuerySchedule.Job u)
    {S T : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S T q g) (l : WhirHonestLayout.Layout)
local notation "Y₀" => request (assignment (WhirHonestNativeSelection.atJob u aux l w j))

theorem support (z : WhirAuxFork.Parent)
    (s : WhirAuxFork.Parent → WhirHonestNativeMaskArithmetic.Stage u)
    (found : parse (key u.base.d z) = some (specialize Y₀ z))
    (eq : WhirHonestNativeMaskAtRoot.decoderStage w u j aux l z = s z) :
    Supported parse (profile u.base) z u.claim s :=
  WhirHonestNativeMaskRule.matched parse Y₀ z s found eq
end

def PublicAt (w : World) (r : Request) (ok : r.table.ready = true) :=
  Supported parse (profile r.table.design.c) (anchor w r ok) r.table.design.claim (stage w r ok)

set_option maxHeartbeats 850000 in
theorem supportRequest (w : World) (r : Request) (ok : r.table.ready = true)
    (z : WhirAuxFork.Parent) (s : WhirAuxFork.Parent → WhirHonestNativeMaskStages.DataAt r ok)
    (found : parse (key r.table.design.c.d z) =
      some (specialize (request (assignment (forRequest w r ok))) z))
    (eq : original w r ok z = s z) :
    Supported parse (profile r.table.design.c) z r.table.design.claim s := by
  exact support parse w (fixed (base r ok)) (chosen r ok w) r.advice.aux r.layout z s found eq

theorem atAnchor (w : World) (r : Request) (ok : r.table.ready = true) :
    current w r ok = stage w r ok (anchor w r ok) := rfl

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (f g : Init) (left : Side 41) (right : Side 25)

local notation "V" => configured c d e l r a first second bs f g left right
local notation "U" => withHeads c d e l r a first second bs
local notation "old" => updated d e l r first second bs
local notation "newPlan" => updated d e (put l f) (put r g) first second bs

local notation "R" => setup t x y V
local notation "ok" => ready t x y V
local notation "Q" => setup t x y U
local notation "yes" => ready t x y U

variable (w : World) (h : Header) (body : Wire 11)
local notation "P" => send t x y c d e l r a first second bs f g left right h body
local notation "ad" => admitted t x y c d e l r a first second bs f g left right h body

local notation "D" => fill Q h body

local notation "Z" => anchor w P ad
local notation "Y" => request (assignment (forRequest w D yes))

set_option maxHeartbeats 900000 in
theorem publicAt (hit : sampled Q yes w)
    (found : parse (key c.profile Z) = some (specialize Y Z)) :
    PublicAt parse w P ad :=
  supportRequest parse w D yes Z (stage w P ad) found
    ((WhirHonestNativeMaskAligned.aligned t x y c d e l r a first second bs f g left right w h body hit).trans
      (atAnchor w P ad))
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskPublic
