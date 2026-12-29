module
public import FormalProof4FHE.HasteBoots.HayateRustUnion
public import FormalProof4FHE.HasteBoots.HayateRustStop
public import FormalProof4FHE.HasteBoots.HayateRustRoutes

@[expose] public section
/-!
# Adaptive choice of entry point, size and stopping time
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAdaptiveStop

open InputIndexedOracle (World Input)
open HayateStatementWords (Key)
open HayatePreprocess (prepare Setup cost)
open HayateCommands (Driver Mode)
open HayateRustReplay (Reached)
open HayateCommandRun (begin)
open HayateRustBreach (failure)
open HayatePublicStart (run verifier start)
open HayateProfileBytes (app)
open HayateFlow (Cursor)
open HayateLocations (Version)
open HayateClean (Work)
open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateFiniteRead (Witness)
open HayateRustEnvelope (Event Bounded)
open HayateRustIncreasing (stops)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateRustSelector (Detector)
open HayateRustStop (Halt unchanged)
open HayateRustAlarm (alarm)
open HayateRustUnion (Index version gates)
open HayateRustPrices (error)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {m i j calls : ℕ} {S B : Type} {d : Setup → Driver S}
    {prof : Protocol16BlowupProfile} {pk : Key} {domain : 34 ≤ m}
    {init : Work (D m) (X m) B → S} {tag : Detector (D m) Index}
def branch (tag : Detector (D m) Index) (domain : 34 ≤ m)
    (prof : Protocol16BlowupProfile) (pk : Key) (calls : ℕ) (d : Setup → Driver S)
    (init : Work (D m) (X m) B → S) (n : ℕ) (idx : Index) : Event m B :=
  let k := gates idx
  alarm tag idx domain prof pk (version idx) k (Nat.clog 2 k) (k*54) (k*25) calls d n init

def detected (tag : Detector (D m) Index) (domain : 34 ≤ m)
    (prof : Protocol16BlowupProfile) (pk : Key) (calls : ℕ) (d : Setup → Driver S)
    (init : Work (D m) (X m) B → S) (n : ℕ) : Event m B := fun w x =>
  (∃ idx, branch tag domain prof pk calls d init n idx w x) ∧
  Halt d (run m prof pk d w (init x) n).1

theorem grows (le : i ≤ j) (w : World) (x : Work (D m) (X m) B)
    (bad : detected tag domain prof pk calls d init i w x) :
    detected tag domain prof pk calls d init j w x := by
  induction j,le using Nat.le_induction with
  | base => exact bad
  | succ j _ ih =>
    have same := unchanged ih.2
    unfold detected branch alarm HayateRustBreach.failure at ih ⊢
    rw [same]
    exact ih

theorem finite (n : ℕ) (x : Work (D m) (X m) B) :
    Witness m (fun w => detected tag domain prof pk calls d init n w x) := by
  intro w bad
  have h := HayateRustEnvelope.reads _ _ _ _ calls
    (HayatePublicStart.reads m prof pk d n init (fun _ => True))
  obtain ⟨r,fixed⟩ := HayateFinitePath.stable _ w _ _ (h w x bad.1.choose_spec.1.1)
  refine ⟨r,fun y eq => ?_⟩
  have same : run m prof pk d y (init x) n = run m prof pk d w (init x) n :=
    fixed y r le_rfl eq
  dsimp only [detected,branch,alarm,HayateRustBreach.failure]
  rw [same]
  exact bad

theorem bound {l q : ℕ} [Fintype B] [DecidableEq B] (adversary : Circuit m l B)
    (limit : 1830 ≤ m) (queries : q ≤ 2^64) (cap : calls ≤ 2^40) :
    Bounded adversary q (error q calls)
      (stops (detected tag domain prof pk calls d init)) := by
  refine HayateRustIncreasing.bounded finite (fun le => grows le) ?_
  intro n
  have each := fun idx =>
    HayateRustRoutes.fixed (g := gates idx*54) (h := gates idx*25) tag idx
      prof pk domain d n init limit calls cap (version idx) (gates idx)
      (by unfold gates; omega) (by unfold gates; omega)
  have all := HayateRustMenu.bound (tests := branch tag domain prof pk calls d init n)
    adversary domain queries cap (by simp [Index,Fintype.card_prod]) each
  exact all.mono (fun _ _ h => h.1)
end
end FormalProof4FHE.HasteBoots.HayateRustAdaptiveStop
