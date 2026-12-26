module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveHistory

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveIssue
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestCompiledFields (br ks)
open WhirHonestPackageSampler (left right)
open WhirHonestLayout (Layout)
open WhirHonestHeader (Header)
open WhirHonestCompleteResponse (config)
open WhirHonestStreamProfile (profile)
open WhirHonestNativeMaskAccept (Answer)
open WhirHonestNativeMaskStart (attach)
open WhirHonestNativeMaskAtRoot (installedStage)
open WhirHonestNativeMaskCase (parent)
open WhirHonestNativeSelection (edit)
open WhirForkPath (Public)
open WhirForkVerifier (Wire)
open WhirGoldFour (K)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable (u : Fixed) (j : Job u) (ref : Public u.base.n u.base.m u.base.k)
    (l : Layout) (h : Header) (v : ℕ → K)

open NativeRootMessage (Digest)
open WhirHonestStageRegistry (payloads)
open WhirHonestPackageSampler (assemble Pair)
open WhirHonestReaderFixed (fixed recipe)
open WhirHonestRegistryPlacement (install)
open WhirHonestRegistryReplay (key)
open WhirHonestReaderTape (recorded)
open WhirHonestQuerySchedule (plan)
local notation "Seed" => WhirHonestQuerySchedule.fixed u j
local notation "Plan" => WhirHonestQuerySchedule.plan u j
local notation "Machine" => config u.base ref
variable (r : World)
local notation "Base" => WhirHonestReaderFixed.fixed r Seed
local notation "Pick" => WhirHonestReaderFixed.recipe r Seed Plan

set_option maxRecDepth 4096 in
def initialized (id : Digest) (out : Pair Pick) : Fixed :=
  install Base id (assemble (Base).aux Pick out) ⟨le_rfl,le_rfl⟩

set_option maxRecDepth 4096 in
def emit (id : Digest) (out : Pair Pick) : World → Option (Wire u.base.k) :=
  let t := initialized u j r id out
  WhirHonestNativeMaskMint.proof (compiled t) ref l h u.aux
    (br t (left Pick)) (ks t (right Pick)) v

set_option maxRecDepth 4096 in
theorem records :
    Stable (fun w => payloads (Base).base.d (Base).base.fuel (Base).aux w Pick) := by
  intro w
  have fixed : Stable (fun t => WhirGroundQueries.answer
      (WhirHonestStagePair.both (Base).base.d (Base).base.fuel (Base).aux (Pick).br (Pick).ks) t) :=
    program _
  filter_upwards [fixed w] with z eq
  simp only [payloads,eq]

set_option maxRecDepth 4096 in
def replayed (w : World) : Option (Wire u.base.k) :=
  emit u j ref l h v r (key Machine l Base w)
    (payloads (Base).base.d (Base).base.fuel (Base).aux w Pick) w

set_option maxRecDepth 4096 in
theorem prepared :
    Stable (replayed u j ref l h v r) := by
  have root : Stable (key Machine l Base) :=
    WhirNativeFractionObserveParent.rootChoice Machine l (compiled Base) (Base).aux 0 0
  refine (root.both (records u j r)).bind (g := fun x => emit u j ref l h v r x.1 x.2) ?_
  intro x
  unfold emit
  exact WhirNativeFractionObserveMint.minted _ _ _ _ _ _ _ _

set_option maxRecDepth 4096 in
theorem issued : Stable (fun w => WhirHonestNativeMaskIssue.proof w u j ref l h v) :=
  (WhirNativeFractionObserveHistory.captured Seed Plan).bind
    (g := replayed u j ref l h v)
    (prepared u j ref l h v)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveIssue
