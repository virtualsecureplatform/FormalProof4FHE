module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCompare
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReuse

@[expose] public section
/-! Reconstruct both registered messages from the populated request at its honest parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskMatch
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeMaskSelect (attempt prepared select selection sufficient)
open WhirHonestNativeMaskProducer (retained roots unchanged)
open WhirHonestCompleteCollect (chosen sampled)
open WhirHonestAdaptivePlan (value)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestDenominatorPair (Pair)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeMaskStage (Init put)
open WhirHonestNativeDispatch (fill)
open WhirHonestStreamProfile (profile)
open WhirTableInput (Side)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
open WhirHonestNativeMaskRequest (configured send admitted)
open WhirHonestNativeInitial (guarded native)
open WhirHonestNativeRecord (start)
open WhirHonestCompleteCoverage (producer)
open WhirHonestFourRoots (Roots)
open WhirHonestNativeHeaders (updated)
open WhirHonestNativeMaskCase (expected actual visible collected)
open WhirHonestNativeMaskView (change)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestStreamDesign (Request)
open WhirHonestRecipeSelection (FirstOnly)
noncomputable section

private theorem edited (u : WhirFixedAssignment.Fixed) (w : World)
    (h : Header) (body : Wire u.base.k) (j : WhirHonestQuerySchedule.Job u) :
    visible u (WhirHonestNativeSelection.edit u h body j) w = visible u j w := rfl

private theorem keep (u : WhirFixedAssignment.Fixed) (w : World)
    (h : Header) (body : Wire u.base.k) (i j : WhirHonestQuerySchedule.Job u)
    (eq : i = WhirHonestNativeSelection.edit u h body j) :
    visible u i w = visible u j w := by
  rw [eq]
  exact edited u w h body j

private theorem compare (u : WhirFixedAssignment.Fixed)
    (jobs : NativeRootMessage.Digest → WhirHonestPackageRun.InputPlan u)
    (room : ∀ i, WhirHonestRegistryPlacement.Within u i (jobs i).base)
    (h : Header) (body : Wire u.base.k)
    {S T : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S T q g)
    (l : WhirHonestLayout.Layout)
    (fields : Roots → WhirHonestCommitPlan.Fields u.base.index u.base.k)
    (w : World) (first : FirstOnly l) :
    visible u (WhirHonestQuerySampling.selected u jobs room aux l
      (fun rs => {fields rs with header := h, body := WhirHonestCompleteBody.body body}) w) w =
    visible u (WhirHonestQuerySampling.selected u jobs room aux l fields w) w :=
  keep u w h body _ _ (WhirHonestNativeSelection.write u jobs room h body aux l fields w first)

private theorem preserve (r : Request) (ok : r.table.ready = true) (w : World)
    (h : Header) (body : Wire r.table.design.c.k) (first : FirstOnly r.layout) :
    expected w (fill r h body) ok = expected w r ok :=
  compare (fixed (base r ok)) (plans (base r ok)) (space (base r ok)) h body
    r.advice.aux r.layout r.fields w first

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

set_option maxHeartbeats 750000 in
theorem registered (hit : sampled Q yes w) :
    actual w P ad = change (rl := 186) (rr := 25) f g (expected w Q yes) := by
  have pre := WhirHonestNativeDispatch.stable R ok h body (settings t x y V)
  have done := WhirHonestNativeMaskReuse.submitted t x y c d e l r a first second bs f g
    left right w h body hit
  exact (collected w P ad pre done.1).trans
    ((preserve R ok w h body (settings t x y V).first).trans
      (WhirHonestNativeMaskCompare.rerun t x y c d e l r a first second bs f g left right w hit))
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskMatch
