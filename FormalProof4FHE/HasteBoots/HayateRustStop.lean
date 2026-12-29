module
public import FormalProof4FHE.HasteBoots.HayateRustPublicRun
public import FormalProof4FHE.HasteBoots.HayateRustIncreasing

@[expose] public section
/-!
# A single exceptional event for all terminating calls

At a returned public verifier state the command driver performs no
further oracle reads. The archived execution is unchanged at every
later deadline. Each finite deadline has the same concrete bound.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustStop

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 25000
variable {m i j k e g h calls : ℕ} {S B : Type} {d : Setup → Driver S}
    {prof : Protocol16BlowupProfile} {pk : Key} {w : World} {s t : S}
    {c : Cursor} {xs : List Input} {ver : Version} {domain : 34 ≤ m}
    {init : Work (D m) (X m) B → S}
def Halt (d : Setup → Driver S) (z : Option (Mode (HayatePreprocessed.State S))) :=
  ∃ a c t, z = some (.ready c (.pure a,t)) ∧ ∀ n, d a n c t = .next t

theorem halt (limit : 1830 ≤ m)
    (ready : Reached m (d (prepare prof pk w)) app w (HayatePublicStart.id prof w,s)
      i xs c t)
    (done : ∀ n, d (prepare prof pk w) n c t = .next t) :
    Halt d (run m prof pk d w s i).1 := by
  rw [HayatePublicStart.equal m prof pk d w s i limit,
    HayatePreprocessed.run_eq prof pk d m w _ i limit,ready.ran]
  exact ⟨_,c,t,rfl,done⟩

theorem unchanged (stop : Halt d (run m prof pk d w s i).1) :
    run m prof pk d w s (i+1) = run m prof pk d w s i := by
  let n := cost prof + i
  let v := verifier m prof d
  let z := run m prof pk d w s i
  have nz : 0 < n := by unfold n cost; omega
  obtain ⟨setup,c,t,eq,done⟩ := stop
  change z.1 = _ at eq
  change (HayateXofReader.run (HayateArchive.capture v) w (start prof pk s,[]) (n+1)) = z
  rw [HayateXofReader.run]
  change (v.advance n z.1 ((v.ask n z.1).map _),
    z.2 ++ HayateArchive.save (v.ask n z.1) ((v.ask n z.1).map _)) = z
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero nz.ne'
  rw [ha,eq]
  apply Prod.ext
  · rw [eq]
    simp only [v,verifier,HayateFirstHash.verifier,HayateReaderProgram.machine,
      HayateReaderProgram.atStep,HayateFirstHash.program,HayateCommands.program,
      HayateHashDriver.driver,done]
    rfl
  · simp only [v,verifier,HayateFirstHash.verifier,HayateReaderProgram.machine,
      HayateReaderProgram.atStep,HayateFirstHash.program,HayateCommands.program,
      HayateHashDriver.driver,done]
    exact List.append_nil _
def detected (domain : 34 ≤ m) (prof : Protocol16BlowupProfile) (pk : Key)
    (ver : Version) (k e g h calls : ℕ) (d : Setup → Driver S)
    (init : Work (D m) (X m) B → S) (i : ℕ) : Event m B := fun w x =>
  failure domain prof pk ver k e g h calls d i init w x ∧
  Halt d (run m prof pk d w (init x) i).1

theorem grows (le : i ≤ j) (w : World) (x : Work (D m) (X m) B)
    (bad : detected domain prof pk ver k e g h calls d init i w x) :
    detected domain prof pk ver k e g h calls d init j w x := by
  induction j,le using Nat.le_induction with
  | base => exact bad
  | succ j _ ih =>
    have same := unchanged ih.2
    unfold detected HayateRustBreach.failure at ih ⊢
    rw [same]
    exact ih

theorem finite (i : ℕ) (x : Work (D m) (X m) B) :
    Witness m (fun w => detected domain prof pk ver k e g h calls d init i w x) := by
  intro w bad
  have h := HayateRustEnvelope.reads _ _ _ _ calls
    (HayatePublicStart.reads m prof pk d i init (fun _ => True))
  obtain ⟨r,fixed⟩ := HayateFinitePath.stable _ w _ _ (h w x bad.1.1)
  refine ⟨r,fun y eq => ?_⟩
  have same : run m prof pk d y (init x) i = run m prof pk d w (init x) i :=
    fixed y r le_rfl eq
  dsimp only [detected,HayateRustBreach.failure]
  rw [same]
  exact bad
theorem bound {l q : ℕ} [Fintype B] [DecidableEq B] (adversary : Circuit m l B)
    (limit : 1830 ≤ m) (queries : q ≤ 2^64) (cap : calls ≤ 2^40)
    (pos : 1 ≤ k) (small : k ≤ 1024) :
    Bounded adversary q (HayateConcrete.error q calls)
      (stops (detected domain prof pk ver k (Nat.clog 2 k) g h calls d init)) := by
  refine HayateRustIncreasing.bounded finite (fun le => grows le) ?_
  intro n
  have each := HayateRustSoundness.fixed (g := g) (h := h) prof pk domain d
    adversary n q init limit queries calls cap ver k pos small
  exact each.mono (fun _ _ h => h.1)
end
end FormalProof4FHE.HasteBoots.HayateRustStop
