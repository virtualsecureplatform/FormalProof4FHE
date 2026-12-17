module
public import FormalProof4FHE.HasteBoots.WhirHonestNativePrefixes

@[expose] public section
/-! Build the prelude frame certificate for the actual installed parent
and recover its request from the public decoder at that parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeReceipts
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage seed)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeRecord (start)
open WhirHonestFourRoots (Roots)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open OracleProgram (Program)

open WhirHonestCompleteCollect (base sampled)
open WhirHonestCompleteIssue (Frames job assignment recipe)
open WhirHonestNativeCaptured (Written)
open WhirHonestStreamDesign (Request)
open WhirHonestNativeDispatch (fill)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
open WhirHonestQueryInputs (fixed)
open WhirHonestNativeShared (Success chosen)
open WhirHonestNativeBoundPlan (recordHeader send)
open WhirHonestNativeSelection (forRequest)
open WhirHonestNativeRoute (publicDecoder)
noncomputable section

section
open WhirHonestCompleteInstalled (target selected)
open WhirHonestNativeCaptured (AtJob)
variable {S R : Type} {q e : ℕ} (aux : WhirOodBinding.Auxiliary S R q e)
    (layout : WhirHonestLayout.Layout) (u : WhirFixedAssignment.Fixed)
    (w : World) (j : WhirHonestQuerySchedule.Job u)
def actual := WhirHonestCompleteWritten.a (target aux layout u w j) (selected u w j) w
  aux layout j.h

def Proof (g : Wire u.base.k) :=
  Frames w aux layout u j (actual aux layout u w j) g

theorem buildFrames (head : Header) (g : Wire u.base.k)
    (hh : j.h.header = head ∧ j.h.body = WhirHonestCompleteBody.body g)
    (heads : AtJob aux layout u w j) :
    Proof aux layout u w j g ∧ (actual aux layout u w j).prior = head.prior :=
  ⟨⟨rfl,hh.2,heads⟩,congrArg Header.prior hh.1⟩
end

section
variable (r : Request) (ok : r.table.ready = true) (w : World)
def parent := actual r.advice.aux r.layout (fixed (base r ok)) w (job r ok w)
def Evidence (g : Wire r.table.design.c.k) :=
  Proof r.advice.aux r.layout (fixed (base r ok)) w (job r ok w) g

variable (head : Header) (g : Wire r.table.design.c.k)
local notation "msg" => fill r head g

theorem evidence (hit : sampled msg ok w) (heads : Written msg ok w) :
    Evidence msg ok w g ∧ (parent msg ok w).prior = head.prior := by
  have h := WhirHonestNativeDispatch.written r ok head g w hit
  exact buildFrames r.advice.aux r.layout (fixed (base r ok)) w (job msg ok w) head g h heads
end

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
local notation "D" => publicDecoder t x y c d e l r a first second
variable (w : World)
local notation "U" => chosen t x y c d e l r a first second w
local notation "ok" => ready t x y U

def Certified :=
  ∀ (roots : WhirHonestNativeResult.Roots) (cursor : Fin 32265) (g : Wire (U).c.k),
    let req := send t x y U roots cursor w g
    let z := parent req ok w
    Evidence req ok w g ∧
    D (WhirAuxFork.key c.profile z) =
      some (WhirHonestDecoderCase.specialize (WhirPbsAssignment.request
        (WhirFixedAssignment.assignment (forRequest w req ok))) z)

theorem certify (h : Success t x y c d e l r a first second w) :
    Certified t x y c d e l r a first second w := by
  intro roots cursor g req z
  let head := recordHeader t x y U roots cursor w
  have heads := WhirHonestNativePrefixes.written t x y c d e l r a first second w h head g
  have pair := evidence (setup t x y U) ok w head g (h.all head g).1 heads
  exact ⟨pair.1,(WhirHonestNativeRecovery.recover t x y c d e l r a first second w h
    roots cursor g).2 z pair.2⟩

theorem bound :
    law {u | ¬ Certified t x y c d e l r a first second u} ≤ 1 / 2^128 := by
  refine (MeasureTheory.measure_mono ?_).trans
    (WhirHonestNativeShared.bound t x y c d e l r a first second)
  exact fun u bad h => bad (certify t x y c d e l r a first second u h)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeReceipts
