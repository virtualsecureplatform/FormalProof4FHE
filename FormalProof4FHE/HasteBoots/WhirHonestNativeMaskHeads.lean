module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReuse
public import FormalProof4FHE.HasteBoots.WhirHonestNativeReceipts

@[expose] public section
/-! The selected headers still anchor both branches in the populated verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskHeads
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
open WhirHonestNativeCaptured (Captured Written transport)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestNativeDispatch (stable)
open WhirHonestNativeReceipts (Evidence)
open WhirHonestNativeMaskProducer (same)
open WhirHonestLoop (Run)
open WhirHonestChainWriter (write)
open WhirHonestCompleteAnchor (Includes)
noncomputable section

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

local notation "S" => WhirHonestNativeSelect.select t x y c d e l r a first second
variable (w : World) (choice : bs = value (WhirHonestNativeSelect.select t x y c d e l r a first second) w)
include choice

theorem capture (key : NativeRootMessage.Digest) :
    Captured (fixed (base R ok)) (plans (base R ok) key) (V).fields (value (start R ok) w) w := by
  rw [roots]
  have ch : bs = value (WhirHonestNativeSelect.choose c d e l r a first second
      (value (start Q yes) w)) w := by
    subst bs
    exact WhirHonestNativePrefixes.choice t x y c d e l r a first second w
  have cap := WhirHonestNativePrefixes.capture t x y c d e l r a first second bs
    (value (start Q yes) w) w key ch
  intro bl dr i j obs run p q hp hq
  change Run w (guarded V (value (start Q yes) w)) ((bl,i),(dr,j)) obs at run
  rw [same] at run
  have orig := cap bl dr i j obs run p q hp hq
  exact orig

variable (h : Header) (body : Wire 11)
local notation "P" => send t x y c d e l r a first second bs f g left right h body
local notation "ad" => admitted t x y c d e l r a first second bs f g left right h body

theorem written (hit : sampled Q yes w) :
    Evidence P ad w body ∧ (WhirHonestNativeReceipts.parent P ad w).prior = h.prior := by
  have s := WhirHonestNativeMaskReuse.submitted t x y c d e l r a first second bs f g left right w
    h body hit
  apply WhirHonestNativeReceipts.evidence R ok w h body s.1
  apply transport P ad w (stable R ok h body (settings t x y V)) s.1
  exact capture t x y c d e l r a first second bs f g left right w choice
    (WhirHonestCompleteIssue.job P ad w).key
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskHeads
