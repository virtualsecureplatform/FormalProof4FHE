module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteAligned

@[expose] public section
/-! Replay the written prelude and recover both challenge anchors in the charged observations. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteWritten
open InputIndexedOracle NativeTranscript
open WhirLookupRegistration (branch verify)
open WhirHonestPreludePair (par)
open WhirHonestPackageRun (InputPlan)
open WhirHonestCommitPlan (Fields)
open WhirHonestCompiledWriter (Valid trace install commitments attached)
open WhirHonestCompiledPackage (parent)
open WhirHonestProducerPair (exact_log branches)
open WhirHonestCompleteAnchor (Includes anchor sample)
open WhirHonestCompletePrelude (Branches job)
open WhirHonestCompleteLogs (Pair)
open WhirHonestProducerCost (budget)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirFixedAssignment (Fixed compiled)
open WhirRootRegistration (packets)
open WhirDeltaExecution (Built)
open WhirPreludeTrace (events)
open WhirSharedMachine (shared)
noncomputable section

variable (u : Fixed) (x : InputPlan u) (w : World)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (h : Fields u.base.index u.base.k) (r s : Built)

abbrev c := compiled (install u x w aux l h)
abbrev a := parent u x w aux l h.header

def Headers :=
  let p := trace u x w aux l h r s
  let pkg := packets u.base.reg (a u x w aux l h)
  Includes u.base.d u.base.fuel u.base.attempts w (branch u.base.br p.start p.left)
    pkg.job.layout.plan.left pkg.left.payload.head ∧
  Includes u.base.d u.base.fuel u.base.attempts w (branch u.base.ks p.start p.right)
    pkg.job.layout.plan.right pkg.right.payload.head

theorem stages (ok : Valid u x w aux l h r s) :
    ∃ y z, Pair w (c u x w aux l h) (a u x w aux l h) y z := by
  obtain ⟨_,run⟩ := ok.packageRun
  obtain ⟨br,ks⟩ := WhirHonestPackageFields.stages u.base.d u.base.fuel u.aux x
    (WhirHonestCombined.observed w (congrArg Prod.fst run)) ok.routes ok.readers
  exact ⟨_,_,sample _ _ _ _ _ _ _ _ br,sample _ _ _ _ _ _ _ _ ks⟩

set_option maxHeartbeats 900000 in
theorem replay (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)
    (ok : Valid u x w aux l h r s) (heads : Headers u x w aux l h r s) :
    ∃ xs, Branches (c u x w aux l h) hl hr w (a u x w aux l h) h.body xs ∧
      xs.length ≤ budget u.base.fuel u.base.attempts u.base.br u.base.ks := by
  let p := trace u x w aux l h r s
  let mode := (install u x w aux l h).base.mode
  let v := commitments u x w aux l
  have eq : par mode w p = a u x w aux l h := attached u x w aux l h r s
  obtain ⟨b,d,log,run⟩ := ok.produced
  have le := WhirHonestProducerCost.pair u.base.d u.base.fuel u.base.attempts (shared w) u.aux x h v b d
  unfold NativeBabyBearLookupLogBudget.Entries at le
  rw [run] at le
  refine ⟨log,?_,le⟩
  have raw := exact_log _ _ _ _ _ _ _ _ _ run
  have prod := branches _ _ _ _ _ _ _ _ _ run
  obtain ⟨_,pkg⟩ := ok.packageRun
  have both := WhirHonestPackagePrelude.both u.base.d u.base.fuel u.base.attempts mode w p
    u.aux x prod ok.routes pkg
  have align := WhirHonestCompleteAligned.aligned u.base.d u.base.fuel u.base.attempts mode w p
    u.aux x prod ok.routes pkg
  constructor
  · rfl
  · rw [← eq]; exact raw
  · rw [← eq]
    apply WhirHonestCompletePath.linked _ _ _ mode w p (job (c u x w aux l h) hl hr)
    · rw [eq]; exact ⟨both.br,both.ks⟩
    · unfold WhirHonestCompletePath.Wired
      rw [eq]; exact align
  · have left := anchor _ _ _ _ _ _ _ _ _ _ both.br heads.1
    have right := anchor _ _ _ _ _ _ _ _ _ _ both.ks heads.2
    obtain ⟨ls,rs,br,ks,rfl⟩ := (WhirHonestProducerPair.split _ _ _ _ _ _ _ _ _).mp run
    unfold WhirHonestProducerPair.br at br
    unfold WhirHonestProducerPair.ks at ks
    have el : events w (verify u.base.br u.base.d u.base.fuel u.base.attempts
      (branch u.base.br p.start p.left)) = ls :=
        congrArg Prod.snd (WhirHonestBranchProducer.replay _ _ _ _ _ _ _ _ _ _ br)
    have er : events w (verify u.base.ks u.base.d u.base.fuel u.base.attempts
      (branch u.base.ks p.start p.right)) = rs :=
        congrArg Prod.snd (WhirHonestBranchProducer.replay _ _ _ _ _ _ _ _ _ _ ks)
    erw [el] at left
    erw [er] at right
    obtain ⟨i,j,pre,hit⟩ := left
    obtain ⟨k,t,sub,yes⟩ := right
    exact ⟨⟨i,j,pre,WhirPreludeTrace.extend hit (List.sublist_append_left _ _)⟩,
      ⟨k,t,sub,WhirPreludeTrace.extend yes (List.sublist_append_right _ _)⟩⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteWritten
