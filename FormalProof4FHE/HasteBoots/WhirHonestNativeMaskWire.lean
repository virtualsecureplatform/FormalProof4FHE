module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskInputs
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskMatch
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCheck

@[expose] public section
/-! Run both openings with the actual registry returned by the populated collector. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskWire
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeSelect (select)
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
open WhirHonestNativePairedWire (left right registry)
open WhirHonestNativeVeilReader (input)
open WhirHonestNativeRegistry (main)
open WhirStageReader (Spec Package)
open WhirLookupRegistration (Setup)
open WhirTableInput (groups payload)
open WhirHonestLoop (Run)
open WhirMainStages (bits)
open WhirHonestNativeMaskInputs (request checks)
open WhirHonestNativeMaskCase (expected actual anchor)
open WhirHonestNativeMaskView (view change)
open WhirHonestCompleteCollect (sampled picked price collector)
open WhirHonestCompleteReceipt (caseAt)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestStreamDesign (prepare Request)
noncomputable section

def Collected (q : Request) (w : World) :=
  ∃ (ok : q.table.ready = true) (hl : 0 < (caseAt q ok w).gl) (hr : 0 < (caseAt q ok w).gr),
    value (prepare q) w = some (picked q ok w) ∧ cost (prepare q) w ≤ price q ok ∧
    ∃ obs, Run w (WhirHonestAdaptiveReceipts.checks (caseAt q ok w) hl hr (anchor w q ok)) () obs ∧
      obs.length ≤ 150780

private theorem collect (q : Request) (ok : q.table.ready = true) (w : World)
    (hl : 0 < (caseAt q ok w).gl) (hr : 0 < (caseAt q ok w).gr)
    (stable : WhirHonestCompleteIssue.Static q ok) (mode : q.install = false)
    (hit : sampled q ok w)
    (done : ∃ obs, Run w (WhirHonestAdaptiveReceipts.checks (caseAt q ok w) hl hr
      (anchor w q ok)) () obs ∧ obs.length ≤ 150780) : Collected q w := by
  obtain ⟨selected,bound⟩ := collector q ok w stable.first mode hit
  exact ⟨ok,hl,hr,selected,bound,done⟩

section
open WhirHonestNativeMaskCase (Views atJob parent)
open WhirHonestQuerySelector (installed)
open WhirFixedAssignment (compiled)
variable (i : WhirFixedAssignment.Fixed) (j : WhirHonestQuerySchedule.Job i) (w : World)
    {S T : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S T q g) (layout : WhirHonestLayout.Layout)
local notation "cfg" => compiled (installed aux layout i w j)
local notation "par" => parent i j w aux layout

private theorem transfer (hl : 0 < (cfg).gl) (hr : 0 < (cfg).gr)
    (data : Views i) (same : atJob i j w aux layout = data) :
    let c := cfg
    WhirHonestAdaptiveReceipts.checks c hl hr par =
      WhirHonestNativeMaskCheck.verify c.pow18 c.d c.fuel c.x c.y c.lc c.rc c.left c.right
        hl hr par data := by
  intro c
  rw [WhirHonestNativeMaskCheck.actual]
  exact congrArg (WhirHonestNativeMaskCheck.verify c.pow18 c.d c.fuel c.x c.y c.lc c.rc
    c.left c.right hl hr par) same
end

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (v : Blinding 186) (u : Blinding 25) (w : World)
    {s t' : Setup} {n m pl pk : ℕ} {bl : Spec pl 186} {dr : Spec pk 25}
    (p : Package bl dr s t' n m 11)
    (valid : WhirTableSlots.Valid (main t x y w c.lc) (2^39))
    (h : Header) (body : Wire 11)

local notation "F" => input v a c.profile (WhirHonestNativeMinePlan.Packet.cfg (left p a))
local notation "G" => input u a c.profile (WhirHonestNativeSwitchPacket.Packet.cfg (right p a))
local notation "B" => WhirHonestNativePairedCheck.first t x y c w p a v valid
local notation "K" => WhirHonestNativePairedCheck.second t x y c w p a u
local notation "L" => install v l
local notation "R" => install u r

local notation "Q" => request t x y c d e l r a first second bs v u w p valid h body
local notation "U" => withHeads c d e L R a first second bs
local notation "ok" => WhirHonestNativeMaskRequest.admitted t x y c d e L R a first second bs F G B K h body
local notation "C" => caseAt Q ok w
local notation "P" => anchor w Q ok

set_option maxRecDepth 4096
set_option maxHeartbeats 750000
theorem align (hit : sampled (setup t x y U) (ready t x y U) w)
    (src : expected w (setup t x y U) (ready t x y U) = view p) :
    WhirHonestAdaptiveReceipts.checks C (show 0 < 41 by decide) (show 0 < 25 by decide) P =
      checks t x y c d e l r a first second bs v u w p valid h body P := by
  have eq : actual w Q ok = change (rl := 186) (rr := 25) F G (view p) :=
    (WhirHonestNativeMaskMatch.registered t x y c d e L R a first second bs F G B K w h body
      hit).trans (congrArg (change (rl := 186) (rr := 25) F G) src)
  refine (transfer (WhirHonestQueryInputs.fixed (WhirHonestCompleteCollect.base Q ok))
    (WhirHonestCompleteCollect.chosen Q ok w) w (Q).advice.aux (Q).layout (show 0 < 41 by decide) (show 0 < 25 by decide)
    (change (rl := 186) (rr := 25) F G (view p)) eq).trans ?_
  change WhirHonestNativeMaskCheck.verify c.pow18 c.profile 9 c.first c.second c.lc c.rc B K
    (by decide) (by decide) P (change (rl := 186) (rr := 25) F G (view p)) = _
  rfl

theorem run (hit : sampled (setup t x y U) (ready t x y U) w)
    (src : expected w (setup t x y U) (ready t x y U) = view p)
    (done : ∀ parent, ∃ obs, Run w (checks t x y c d e l r a first second bs v u w p valid h body
      parent) () obs ∧ obs.length ≤ 150780) : Collected Q w := by
  let conf := WhirHonestNativeMaskRequest.configured c d e L R a first second bs F G B K
  have pre := WhirHonestNativeDispatch.stable (setup t x y conf) (ready t x y conf)
    h body (settings t x y conf)
  have sample := WhirHonestNativeMaskReuse.submitted t x y c d e L R a first second bs F G B K w
    h body hit
  apply collect Q ok w (show 0 < 41 by decide) (show 0 < 25 by decide) pre rfl sample.1
  rw [align t x y c d e l r a first second bs v u w p valid h body hit src]
  exact done P

def Delivered := ∃ valid : WhirTableSlots.Valid (main t x y w c.lc) (2^39),
  ∀ head proof, WhirHonestNativeMaskInputs.Filled t x y c d e l r a first second bs v u w p valid head proof ∧
    WhirHonestNativeMaskInputs.Prepared t x y c d e l r a first second bs v u w p valid head proof ∧
    Collected (request t x y c d e l r a first second bs v u w p valid head proof) w ∧
    ∀ parent, ∃ obs, Run w (checks t x y c d e l r a first second bs v u w p valid head proof
      parent) () obs ∧ obs.length ≤ 150780

theorem deliver (hit : sampled (setup t x y U) (ready t x y U) w)
    (src : expected w (setup t x y U) (ready t x y U) = view p)
    (pass : WhirHonestNativePairedCheck.Verified t x y c w p a v u) :
    Delivered t x y c d e l r a first second bs v u w p := by
  obtain ⟨slot,all⟩ := WhirHonestNativeMaskInputs.deliver t x y c d e l r a first second bs v u w p hit pass
  refine ⟨slot,fun head proof => ?_⟩
  obtain ⟨filled,prepared,done⟩ := all head proof
  exact ⟨filled,prepared,run t x y c d e l r a first second bs v u w p slot head proof hit src done,done⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskWire
