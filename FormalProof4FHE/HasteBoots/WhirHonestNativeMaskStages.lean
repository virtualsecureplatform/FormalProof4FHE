module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReplay
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReady
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCase

@[expose] public section
/-! Compare the compiled arithmetic stages across the selected branch, including the fallback. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskStages
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeMaskSelect (prepared select selection)
open WhirHonestNativeMaskProducer (roots)
open WhirHonestCompleteCollect (chosen sampled)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestDenominatorPair (Pair)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeMaskStage (Init put)
open WhirTableInput (Side)
open WhirHonestNativeMaskRequest (configured)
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
open WhirHonestNativeMaskReplay (placed)
open WhirHonestNativeMaskArithmetic (arithmetic)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (fixed)
open WhirHonestNativeMaskReady (raw)

variable (w : World)
local notation "A" => fixed (base R ok)
local notation "B" => fixed (base Q yes)

open WhirHonestStreamDesign (Request)
open WhirPbsHonest (honest)

set_option maxHeartbeats 900000 in
theorem retarget (key : NativeRootMessage.Digest)
    (i : Chain (br b) equations gates) (j : Chain (ks z) equations gates)
    (p : Positions old i j) (hit : Ready c.profile 9 a w (recipe old i j p)) :
    placed c.profile 9 a w (recipe newPlan i j ⟨p.leftPos,p.rightPos⟩)
      (B).claim (honest (B).claim a ((B).wiring key)) ((B).room key) =
    placed c.profile 9 a w (recipe old i j p)
      (B).claim (honest (B).claim a ((B).wiring key)) ((B).room key) :=
  WhirHonestNativeMaskReplay.same c.profile 9 a w (recipe old i j p)
    (B).claim (honest (B).claim a ((B).wiring key)) ((B).room key) f g hit

abbrev DataAt (r : Request) (hr : r.table.ready = true) :=
  WhirHonestNativeMaskArithmetic.Stage (fixed (base r hr))

def expected (w : World) (r : Request) (hr : r.table.ready = true) : DataAt r hr :=
  arithmetic (fixed (base r hr)) (chosen r hr w) w

def material (u : WhirFixedAssignment.Fixed) (j : WhirHonestQuerySchedule.Job u) (w : World) :=
  placed u.base.d u.base.fuel u.aux w (WhirHonestQuerySchedule.plan u j) u.claim
    (honest u.claim u.aux (u.wiring j.key)) ((WhirHonestQuerySchedule.fixed u j).room j.key)

private theorem compute (u : WhirFixedAssignment.Fixed) (j : WhirHonestQuerySchedule.Job u)
    (w : World) : arithmetic u j w = material u j w := rfl

def Rel (s q : Request) (hs : s.table.ready = true) (hq : q.table.ready = true)
    (fn : DataAt q hq → DataAt s hs)
    (j : WhirHonestQuerySchedule.Job (fixed (base s hs)))
    (i : WhirHonestQuerySchedule.Job (fixed (base q hq))) :=
  prepared q hq w i → material (fixed (base s hs)) j w = fn (material (fixed (base q hq)) i w)

private theorem through (s q : Request) (hs : s.table.ready = true) (hq : q.table.ready = true)
    (fn : DataAt q hq → DataAt s hs)
    (h : Rel w s q hs hq fn (chosen s hs w) (chosen q hq w)) (hit : sampled q hq w) :
    expected w s hs = fn (expected w q hq) := by
  unfold expected
  rw [compute,compute]
  exact h hit.ready

set_option maxHeartbeats 900000 in
theorem atChains (rs : Roots)
    (i : Chain (br b) equations gates) (j : Chain (ks z) equations gates)
    (p : Positions old i j) :
    Rel w R Q ok yes id
      ⟨rs 0,WhirHonestQueryInputs.plans (base R ok) (rs 0), (R).fields rs,i,j,
        ⟨p.leftPos,p.rightPos⟩,WhirHonestQueryInputs.space (base R ok) (rs 0)⟩
      ⟨rs 0,WhirHonestQueryInputs.plans (base Q yes) (rs 0), (Q).fields rs,i,j,
        p,WhirHonestQueryInputs.space (base Q yes) (rs 0)⟩ := by
  unfold Rel material id
  exact retarget t x y c d e l r a first second bs f g w (rs 0) i j p

set_option maxHeartbeats 900000 in
theorem built (rs : Roots) (o : Option (Pair (br b) (ks z) equations gates)) :
    Rel w R Q ok yes id
      (select R ok rs o) (select Q yes rs o) := by
  have eq := atChains t x y c d e l r a first second bs f g left right w rs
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
    Rel w R Q ok yes id (chosen R ok w) (chosen Q yes w) := by
  rw [selection,selection,roots,raw]
  exact built t x y c d e l r a first second bs f g left right w _ _

theorem rerun (hit : sampled Q yes w) :
    expected w R ok = expected w Q yes :=
  through w R Q ok yes id
    (matched t x y c d e l r a first second bs f g left right w) hit
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskStages
