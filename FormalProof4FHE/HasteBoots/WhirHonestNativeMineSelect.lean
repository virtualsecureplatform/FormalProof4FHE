module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMineCapture
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMineBound

@[expose] public section
/-! Return the actual initialized blind rotation packet after header selection. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMineSelect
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
open WhirHonestNativeMinePlan (Packet)
open WhirHonestNativeMineBound (Ready)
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
    (WhirHonestPackageSampler.left (WhirHonestNativeTaped.replay f j s)).v =
      (WhirHonestPackageSampler.left j.seed).v := by
  change (WhirHonestPackageSampler.left (WhirHonestQuerySchedule.plan f j)).v = _
  have eq : WhirHonestPackageSampler.left (WhirHonestQuerySchedule.plan f j) =
      WhirHonestPackageSampler.left j.seed := (WhirHonestRetarget.plans j.seed j.b j.d j.pos).1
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
  ⟨_,_,pkg.left.payload,a⟩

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

theorem source (data : l.source.src.v = rows t x y) (p : Job F × World)
    (seed : p.1.seed = WhirHonestQueryInputs.plans (base R yes) p.1.key) :
    (WhirHonestPackageSampler.left (WhirHonestNativeTaped.replay F p.1 p.2)).v =
      rows t x y := by
  rw [bank,seed]
  exact data

theorem projectLeft (p : Job F × World) (h : Recorded F p.1 p.2 v u)
    (src : (WhirHonestPackageSampler.left (WhirHonestNativeTaped.replay F p.1 p.2)).v =
      rows t x y) :
    Ready t x y c.profile v (extract t x y c d e l r a first second v u bs p) := by
  unfold Ready
  rw [← src]
  exact h.1

theorem selected (data : l.source.src.v = rows t x y) (hit : sampled R yes w) :
    Ready t x y c.profile v (value M w) := by
  have h := WhirHonestNativeMineCapture.both R yes w v u (settings t x y U) hit
    (WhirHonestNativeVeilSeed.programmed t x y c d e l r a first second v u bs)
  have seed := seedOf w R yes (settings t x y U) hit
  have src := source t x y c d e l r a first second v u bs data P seed
  have val := (project (replay R yes) (extract t x y c d e l r a first second v u bs) w).2
  exact (congrArg (Ready t x y c.profile v) val).mpr
    (projectLeft t x y c d e l r a first second v u bs P h src)
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMineSelect
