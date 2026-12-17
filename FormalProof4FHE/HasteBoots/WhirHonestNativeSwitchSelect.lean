module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMinePrelude
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSwitchPacket

@[expose] public section
/-! Return the actual initialized key-switch packet after header selection. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSwitchSelect
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRegistry (smallRows)
open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeSelect (select)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeSwitchPacket (Packet)
open WhirHonestNativeSwitchPacket (Ready)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeCoverage (replay)
open WhirHonestCompleteCollect (base sampled)
open WhirHonestQueryInputs (fixed)
open WhirHonestQuerySchedule (Job)
open WhirHonestNativeTaped (package Recorded)
open WhirLookupRegistration (monitor monitored)
noncomputable section

private theorem project {A B : Type} (p : OracleProgram.Program A) (f : A → B) (w : World) :
    cost (monitor p (fun _ => f)) w = cost p w ∧
    value (monitor p (fun _ => f)) w = f (value p w) := by
  unfold cost value
  rw [monitored]
  exact ⟨rfl,rfl⟩

private theorem bank (f : WhirFixedAssignment.Fixed) (j : Job f) (s : World) :
    (WhirHonestPackageSampler.right (WhirHonestNativeTaped.replay f j s)).v =
      (WhirHonestPackageSampler.right j.seed).v := by
  change (WhirHonestPackageSampler.right (WhirHonestQuerySchedule.plan f j)).v = _
  have eq : WhirHonestPackageSampler.right (WhirHonestQuerySchedule.plan f j) =
      WhirHonestPackageSampler.right j.seed := (WhirHonestRetarget.plans j.seed j.b j.d j.pos).2
  rw [eq]

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory) (v : Blinding 186) (u : Blinding 25)
local notation "L" => install v l
local notation "H" => install u r
local notation "S" => select t x y c d e L H a first second

variable (bs : Input × Input)
local notation "U" => withHeads c d e L H a first second bs
local notation "R" => setup t x y U
local notation "yes" => ready t x y U
local notation "F" => fixed (base R yes)

def extract (p : Job F × World) : Packet :=
  let pkg := package F p.1 p.2
  ⟨_,_,pkg.right.payload,a⟩

def read := monitor (replay R yes) (fun _ => extract t x y c d e l r a first second v u bs)
def pick := OracleProgram.bind S (read t x y c d e l r a first second v u)

variable (w : World)
local notation "M" => read t x y c d e l r a first second v u bs

theorem small : cost M w ≤ 2^45 := by
  rw [read,(project _ _ _).1]
  exact WhirHonestNativeExposure.charge R yes (WhirHonestNativeSeed.shape t x y U) w

local notation "P" => value (replay R yes) w

private theorem seedOf (request : WhirHonestStreamDesign.Request) (yes' : request.table.ready = true)
    (pre : WhirHonestCompleteIssue.Static request yes') (hit : sampled request yes' w) :
    (value (replay request yes') w).1.seed = WhirHonestQueryInputs.plans
      (base request yes') (value (replay request yes') w).1.key := by
  rw [WhirHonestNativeMineCapture.recorded request yes' w pre]
  exact hit.seed

theorem source (data : r.source.src.v = smallRows t x y) (p : Job F × World)
    (seed : p.1.seed = WhirHonestQueryInputs.plans (base R yes) p.1.key) :
    (WhirHonestPackageSampler.right (WhirHonestNativeTaped.replay F p.1 p.2)).v =
      smallRows t x y := by
  rw [bank,seed]
  exact data

theorem projectRight (p : Job F × World) (h : Recorded F p.1 p.2 v u)
    (src : (WhirHonestPackageSampler.right (WhirHonestNativeTaped.replay F p.1 p.2)).v =
      smallRows t x y) :
    Ready t x y c.profile u (extract t x y c d e l r a first second v u bs p) := by
  unfold Ready
  rw [← src]
  exact h.2

theorem selected (data : r.source.src.v = smallRows t x y) (hit : sampled R yes w) :
    Ready t x y c.profile u (value M w) := by
  have h := WhirHonestNativeMineCapture.both R yes w v u (settings t x y U) hit
    (WhirHonestNativeVeilSeed.programmed t x y c d e l r a first second v u bs)
  have seed := seedOf w R yes (settings t x y U) hit
  have src := source t x y c d e l r a first second v u bs data P seed
  have val := (project (replay R yes) (extract t x y c d e l r a first second v u bs) w).2
  exact (congrArg (Ready t x y c.profile u) val).mpr
    (projectRight t x y c d e l r a first second v u bs P h src)

local notation "K" => pick t x y c d e l r a first second v u

theorem price : cost K w ≤ 2^46 := by
  rw [pick,WhirHonestAdaptivePlan.charge]
  exact (Nat.add_le_add (WhirHonestNativeSelectCost.total t x y c d e L H a first second w)
    (small t x y c d e l r a first second v u _ w)).trans (by decide)

theorem assigned (data : r.source.src.v = smallRows t x y)
    (h : WhirHonestNativeShared.Success t x y c d e L H a first second w) :
    Ready t x y c.profile u (value K w) := by
  rw [pick,WhirHonestAdaptivePlan.result]
  exact selected t x y c d e l r a first second v u (value S w) w data h.sample

theorem sameJob :
    (value (WhirHonestNativeMineSelect.read t x y c d e l r a first second v u bs) w,
      value M w) =
    (WhirHonestNativeMineSelect.extract t x y c d e l r a first second v u bs P,
     extract t x y c d e l r a first second v u bs P) :=
  congrArg₂ Prod.mk
    (project (replay R yes)
      (WhirHonestNativeMineSelect.extract t x y c d e l r a first second v u bs) w).2
    (project (replay R yes) (extract t x y c d e l r a first second v u bs) w).2

theorem paired :
    let heads := value S w
    let q := withHeads c d e L H a first second heads
    let p := value (replay (setup t x y q) (ready t x y q)) w
    (value (WhirHonestNativeMineSelect.pick t x y c d e l r a first second v u) w,
     value K w) =
    (WhirHonestNativeMineSelect.extract t x y c d e l r a first second v u heads p,
     extract t x y c d e l r a first second v u heads p) := by
  intro heads q p
  rw [WhirHonestNativeMineSelect.pick,pick,WhirHonestAdaptivePlan.result,
    WhirHonestAdaptivePlan.result]
  exact sameJob t x y c d e l r a first second v u heads w
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSwitchSelect
