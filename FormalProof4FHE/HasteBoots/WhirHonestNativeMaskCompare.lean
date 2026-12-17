module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReady
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCase

@[expose] public section
/-! Compare both registered messages across the selected branch, including the fallback. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCompare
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

open WhirHonestStageRegistry (Ready)
open WhirHonestRetarget (Positions recipe)
open WhirGkrLayout (Chain)
open WhirHonestNativeMaskView (change)
open WhirHonestNativeMaskTape (seen readback)
open WhirHonestNativeMaskCase (visible expected)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (fixed)
open WhirHonestNativeMaskReady (raw)

variable (w : World)
local notation "A" => fixed (base R ok)
local notation "B" => fixed (base Q yes)

set_option maxHeartbeats 650000 in
theorem retarget (i : Chain (br b) equations gates) (j : Chain (ks z) equations gates)
    (p : Positions old i j) (hit : Ready c.profile 9 a w (recipe old i j p)) :
    seen c.profile 9 a w (recipe newPlan i j ⟨p.leftPos,p.rightPos⟩) =
      change f g (seen c.profile 9 a w (recipe old i j p)) :=
  readback c.profile 9 a w f g (recipe old i j p) hit

open WhirHonestStreamDesign (Request)
abbrev DataAt (r : Request) (hr : r.table.ready = true) :=
  WhirHonestNativeMaskView.Side (fixed (base r hr)).base.rl ×
  WhirHonestNativeMaskView.Side (fixed (base r hr)).base.rr

def Rel (s q : Request) (hs : s.table.ready = true) (hq : q.table.ready = true)
    (fn : DataAt q hq → DataAt s hs)
    (j : WhirHonestQuerySchedule.Job (fixed (base s hs)))
    (i : WhirHonestQuerySchedule.Job (fixed (base q hq))) :=
  prepared q hq w i → visible (fixed (base s hs)) j w = fn (visible (fixed (base q hq)) i w)

private theorem through (s q : Request) (hs : s.table.ready = true) (hq : q.table.ready = true)
    (fn : DataAt q hq → DataAt s hs)
    (h : Rel w s q hs hq fn (chosen s hs w) (chosen q hq w)) (hit : sampled q hq w) :
    expected w s hs = fn (expected w q hq) := h hit.ready

set_option maxHeartbeats 850000 in
theorem built (rs : Roots) (o : Option (Pair (br b) (ks z) equations gates)) :
    Rel w R Q ok yes (change (rl := 186) (rr := 25) f g)
      (select R ok rs o) (select Q yes rs o) := by
  have eq := retarget c d e l r a first second bs f g w
  have fallback := eq (plan d e).left (plan d e).right ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  cases o with
  | none => exact fallback
  | some out =>
    unfold select WhirHonestQuerySchedule.build
    dsimp only
    split
    · rename_i p
      split
      · exact eq out.1.1 out.2.1 ⟨p.leftPos,p.rightPos⟩
      · rename_i h
        exact (h ⟨p.leftPos,p.rightPos⟩).elim
    · rename_i h
      split
      · rename_i p
        exact (h ⟨p.leftPos,p.rightPos⟩).elim
      · exact fallback

set_option maxHeartbeats 850000 in
theorem matched :
    Rel w R Q ok yes (change (rl := 186) (rr := 25) f g) (chosen R ok w) (chosen Q yes w) := by
  rw [selection,selection,roots,raw]
  exact built t x y c d e l r a first second bs f g left right w _ _

theorem rerun (hit : sampled Q yes w) :
    expected w R ok = change (rl := 186) (rr := 25) f g (expected w Q yes) :=
  through w R Q ok yes (change (rl := 186) (rr := 25) f g)
    (matched t x y c d e l r a first second bs f g left right w) hit
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCompare
