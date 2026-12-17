module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTape
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMineCapture
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteReceipt

@[expose] public section
/-! Identify the reader specifications and messages in the compiled case at the honest parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCase
open InputIndexedOracle NativeTranscript
open WhirHonestNativeMaskView (view observe)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestReaderTape (recorded)
open WhirHonestStageRegistry (entry Ready)
open WhirHonestCompiledWriter (Valid)
open WhirHonestNativeTaped (package)
open WhirHonestCompleteCollect (base chosen sampled picked)
open WhirHonestCompleteReceipt (caseAt)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteIssue (Static)
open WhirFixedAssignment (Fixed compiled)
open WhirRootRegistration (packets)
open WhirHonestAdaptivePlan (value)
open WhirHonestNativeCoverage (replay)
noncomputable section

variable (u : Fixed) (j : Job u) (w : World)
local notation "T" => recorded (fixed u j) (plan u j) w

abbrev Views (a : Fixed) :=
  WhirHonestNativeMaskView.Side a.base.rl × WhirHonestNativeMaskView.Side a.base.rr

def visible : Views u := observe u.base.d u.base.fuel T
  (view (entry u.base.d u.base.fuel u.aux w (plan u j)))

theorem read (h : Ready u.base.d u.base.fuel u.aux w (plan u j)) :
    view (package u j T) = visible u j w :=
  WhirHonestNativeMaskView.replay w (fixed u j) (plan u j) h

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (l : WhirHonestLayout.Layout)
local notation "V" => target aux l u w j
local notation "X" => selected u w j

def parent := WhirHonestCompleteWritten.a V X w aux l j.h

def atJob : Views u := view (packets (compiled (WhirHonestQuerySelector.installed aux l u w j)).reg
  (parent u j w aux l))

theorem compiledView (h : Ready u.base.d u.base.fuel u.aux w (plan u j))
    (built : ∃ i k, Valid V X w aux l j.h i k) :
    atJob u j w aux l = visible u j w := by
  have same := WhirHonestNativeTaped.same u j aux l w h built
  exact (congrArg view same.symm).trans (read u j w h)

variable (r : Request) (ok : r.table.ready = true)
local notation "I" => base r ok
local notation "F" => WhirHonestQueryInputs.fixed I
local notation "J" => chosen r ok w
local notation "P" => value (replay r ok) w

def anchor := parent F J w r.advice.aux r.layout
def actual := atJob F J w r.advice.aux r.layout
def expected : Views F := visible F J w
def ofPair (u : Fixed) (p : Job u × World) : Views u := view (package u p.1 p.2)

private theorem project (f : Fixed) (job : Job f)
    (h : Ready f.base.d f.base.fuel f.aux w (plan f job)) :
    ∀ y, y = (job,recorded (fixed f job) (plan f job) w) → ofPair f y = visible f job w := by
  rintro _ rfl
  exact read f job w h

set_option maxHeartbeats 750000 in
theorem collected (pre : Static r ok) (hit : sampled r ok w) :
    actual w r ok = expected w r ok := by
  have built := WhirHonestCompleteInstalled.valid r.advice.aux r.layout F w
    (WhirHonestQueryInputs.plans I) J pre.attempts pre.route (WhirHonestQueryInputs.sources I)
    pre.stable pre.result pre.first pre.sep r.fields hit
  exact compiledView F J w r.advice.aux r.layout hit.ready built

theorem original (pre : Static r ok) (hit : sampled r ok w)
    (y : Job F × World) (hy : y = P) :
    ofPair F y = visible F J w :=
  project w F J hit.ready y (hy.trans (WhirHonestNativeMineCapture.recorded r ok w pre))
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCase
