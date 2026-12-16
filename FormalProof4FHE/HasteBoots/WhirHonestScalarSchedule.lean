module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarTests

@[expose] public section
/-! All four alpha and three gamma tests for a reader selected by the collector. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarSchedule
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open OracleProgramMachine (step)
open WhirLifetimeSearch (path)
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Guarded)
open WhirHonestScalarTests (Alpha Gamma alpha gamma)
open WhirMerkleCache (cache)
open WhirSharedMachine (history)
open WhirProbeRound (total)
open scoped Classical
noncomputable section

variable {X Y : Type} (p : Program X) (f : X → Program Y) (pr : Digest)

open WhirMainInner (Readers schedule)
open WhirMainProbe (cfg)
open WhirStageReader (Spec)

variable {g h r Q : ℕ} (ctx : Digest) (grind : g = 17 ∨ g = 18) (base : Readers (Program Y) Y Q) (spec : Spec h r)

def FramedChecks {S R : Type} (machine : S → OracleMachine.Command S R) (start : S)
    (base : Readers S R Q) (spec : Spec h r) (u : World) :=
  let log := (history machine Q start u).2
  let readers := cfg machine ctx pr grind base spec (cache machine start Q u)
  let c := schedule pr grind base
  Alpha pr readers.first.toReader c.first.w 1 17 c.first.cert.A u log ∧
  Gamma pr readers.first u log ∧
  Alpha pr readers.second.toReader c.second.w 4 13 c.second.cert.A u log ∧
  Gamma pr readers.second u log ∧
  Alpha pr readers.third.toReader c.third.w 4 9 c.third.cert.A u log ∧
  Gamma pr readers.third u log ∧
  Alpha pr readers.last c.last.w 3 6 c.last.cert.A u log

def Checks (start : Program Y) (u : World) :=
  FramedChecks pr ctx grind step start base spec u

theorem all {m n : X → ℕ} (family : ∀ x, Spec (m x) (n x)) (guard : Guarded p) : ∃ exc : Set World, law exc ≤ total Q ∧
    ∀ u ∉ exc, (path p u).length ≤ Q →
      Checks pr ctx grind base (family (answer p u)) (OracleProgram.bind p f) u := by
  let c := schedule pr grind base
  let readers := fun x => cfg step ctx pr grind base (family x)
  have l0 := fun x => WhirScheduleRoots.firstChecks step ctx pr grind base (family x)
  obtain ⟨a,sa,ha⟩ := alpha p f Q pr guard (fun x old => (readers x old).first.toReader) (fun x => (l0 x).1)
    c.first.cert c.first.check (by decide) (by decide) c.first.half
  obtain ⟨b,sb,hb⟩ := gamma p f Q pr guard (fun x old => (readers x old).first) (fun x => (l0 x).2)
  have l1 := fun x => WhirScheduleRoots.secondChecks step ctx pr grind base (family x)
  obtain ⟨ec,sc,hc⟩ := alpha p f Q pr guard (fun x old => (readers x old).second.toReader) (fun x => (l1 x).1)
    c.second.cert c.second.check (by decide) (by decide) c.second.half
  obtain ⟨d,sd,hd⟩ := gamma p f Q pr guard (fun x old => (readers x old).second) (fun x => (l1 x).2)
  have l2 := fun x => WhirScheduleRoots.thirdChecks step ctx pr grind base (family x)
  obtain ⟨e,se,he⟩ := alpha p f Q pr guard (fun x old => (readers x old).third.toReader) (fun x => (l2 x).1)
    c.third.cert c.third.check (by decide) (by decide) c.third.half
  obtain ⟨ef,sf,hf⟩ := gamma p f Q pr guard (fun x old => (readers x old).third) (fun x => (l2 x).2)
  have l3 := fun x => WhirScheduleRoots.lastChecks step ctx pr grind base (family x)
  obtain ⟨h,sh,hh⟩ := alpha p f Q pr guard (fun x old => (readers x old).last) l3
    c.last.cert c.last.check (by decide) (by decide) c.last.half
  refine ⟨a ∪ (b ∪ (ec ∪ (d ∪ (e ∪ (ef ∪ (h)))))),?_,?_⟩
  · exact (measure_union_le _ _).trans (add_le_add sa
      ((measure_union_le _ _).trans (add_le_add sb
      ((measure_union_le _ _).trans (add_le_add sc
      ((measure_union_le _ _).trans (add_le_add sd
      ((measure_union_le _ _).trans (add_le_add se
      ((measure_union_le _ _).trans (add_le_add sf
      (sh))))))))))))
  intro u out le
  simp only [Set.mem_union,not_or] at out
  obtain ⟨na,nb,nc,nd,ne,nf,nh⟩ := out
  exact ⟨ha u na le,hb u nb le,hc u nc le,hd u nd le,he u ne le,hf u nf le,hh u nh le⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarSchedule
