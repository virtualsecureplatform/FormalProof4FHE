module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRestore
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSelection

@[expose] public section
/-! Select the two programs from a bounded replay and build the header from its public record. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSample
open InputIndexedOracle NativeTranscript
open WhirHonestNativePublic (Trusted verifier message envelope)
open WhirHonestNativeSeed (Recipe setup ready settings shape)
open WhirHonestNativeResult (Roots binding header)
open WhirHonestNativeFrames (gap)
open WhirHonestNativeRecord (issue)
open WhirHonestNativeBoundPlan (recordHeader)
open WhirHonestCompleteBinding (attachHeader)
open WhirHonestCompleteCollect (base sampled chosen)
open WhirHonestQueryInputs (fixed)
open WhirHonestQuerySchedule (Job)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeCoverage (replay)
open WhirHonestCompleteResponse (rows)
open WhirHonestNativeMaskRestore (restore restored)
open WhirHonestNativeMaskTrace (actual Programs)
open WhirPbsRows (Ciphertext)
open WhirHonestHeader (Header)
open WhirGoldFour (K)
open OracleProgram (Program)
open WhirLookupRegistration (monitor monitored)
noncomputable section

theorem project {A B : Type} (p : Program A) (f : A → B) (w : World) :
    cost (monitor p (fun _ => f)) w = cost p w ∧
    value (monitor p (fun _ => f)) w = f (value p w) := by
  unfold cost value
  rw [monitored]
  exact ⟨rfl,rfl⟩

variable (t : Trusted) (x y : Ciphertext 728) (r : Recipe)
local notation "R" => setup t x y r
local notation "ok" => ready t x y r
local notation "F" => fixed (base R ok)
local notation "P" => replay R ok
variable (rs : Roots) (i : Fin 32265) (h : Header) (v : ℕ → K) (w : World)

def encode (a : Input) := attachHeader (verifier t r.c x y r.aux) (message t r.c x y r.aux)
  (envelope t r.c x y r.aux (binding t x y rs)) (header (gap a) i)

def readHeader := monitor (issue R ok) (fun _ => encode t x y r rs i)

theorem read :
    cost (readHeader t x y r rs i) w ≤ 2^45 ∧
    value (readHeader t x y r rs i) w = recordHeader t x y r rs i w := by
  obtain ⟨a,b⟩ := project (issue R ok) (encode t x y r rs i) w
  exact ⟨(a.trans (WhirHonestNativeRecord.exact R ok w).2).le.trans
    (WhirHonestNativeExposure.charge R ok (shape t x y r) w),b⟩

def decode (j : Job F × World) : Programs r.c.n r.c.m r.c.k :=
  restore F j.1 j.2 (rows r.c) h v

def sample := monitor P (fun _ => decode t x y r h v)

theorem price : cost (sample t x y r h v) w ≤ 2^45 :=
  (project P (decode t x y r h v) w).1.le.trans
    (WhirHonestNativeExposure.charge R ok (shape t x y r) w)

set_option maxHeartbeats 900000 in
theorem recover (hit : sampled R ok w) :
    value (sample t x y r h v) w = actual w h v t x y r := by
  refine (project P (decode t x y r h v) w).2.trans ?_
  refine (congrArg (decode t x y r h v) (WhirHonestNativeMineCapture.recorded R ok w (settings t x y r))).trans ?_
  unfold decode actual
  dsimp only
  exact restored F (chosen R ok w) (rows r.c) h v w hit.digest hit.ready
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSample
