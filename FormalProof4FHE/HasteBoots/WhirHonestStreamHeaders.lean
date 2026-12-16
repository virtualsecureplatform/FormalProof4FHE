module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamMeasurements
import all FormalProof4FHE.HasteBoots.WhirHonestRuleRisk

@[expose] public section
/-! The returned assignment uses the header only at the realized initial roots. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamHeaders
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirHonestLayoutCodes (code Code shared)
open WhirHonestStreamAdvice (Advice)
open WhirHonestWideSelection (installed selector)
open WhirHonestQueryPhases (initial record read task)
open WhirHonestQueryState (decode collectState)
open WhirHonestInstalledState (pre)
open WhirHonestPhaseReplay (collect)
open WhirFixedAssignment (Fixed)
open scoped Classical
noncomputable section

private theorem pair {A B : Type} (p : Program A) (f : A → Program B) (w : World) :
    value (collect p f) w = (value p w,value (f (value p w)) w) := by
  rw [collect,result,result]
  rfl

section
open NativeRootMessage (Digest)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)

variable (u : Fixed) (recipes : Digest → InputPlan u) (room : ∀ r, Within u r (recipes r).base)
    (a : Advice) (l : Layout) (f g : Roots → Fields u.base.index u.base.k) (w : World)

private theorem sameTask (rs : Roots) (h : f rs = g rs) :
    task u recipes f rs = task u recipes g rs := by
  unfold task WhirHonestFixedSampling.build
  rw [h]

private theorem reconstruct (commit : WhirHonestQuerySchedule.Job u × World →
      Program (WhirGroupSlots.Row → WhirHonestDrawRoots.Pair))
    (h : f (value (initial u recipes a.aux l) w) = g (value (initial u recipes a.aux l) w)) :
    decode u recipes room f (value (collect (record u recipes room a.aux l f)
      fun t => commit (read u recipes room f t)) w) =
    decode u recipes room g (value (collect (record u recipes room a.aux l g)
      fun t => commit (read u recipes room g t)) w) := by
  simp only [decode,record,pair,WhirHonestQueryPhases.read,sameTask u recipes f g _ h]

private theorem pureValue {A : Type} (x : A) (v : World) : value (.pure x) v = x := rfl

theorem picks
    (h : f (value (initial u recipes a.aux l) w) = g (value (initial u recipes a.aux l) w)) :
    value (WhirHonestWindowCalls.pick u recipes room a.aux l f) w =
      value (WhirHonestWindowCalls.pick u recipes room a.aux l g) w ∧
    value (WhirHonestQuerySelector.program a.aux l u recipes room f) w =
      value (WhirHonestQuerySelector.program a.aux l u recipes room g) w := by
  constructor
  · unfold WhirHonestWindowCalls.pick
    rw [result,pureValue,result,pureValue]
    unfold pre
    exact reconstruct u recipes room a l f g w (WhirHonestInstalledPacket.commit a.aux l u) h
  · rw [WhirHonestRuleRisk.decoded,WhirHonestRuleRisk.decoded]
    unfold collectState
    exact reconstruct u recipes room a l f g w (WhirHonestQueryState.commit u a.aux l) h

end

abbrev Header (s : Checked) := Fields s.design.c.index s.design.c.k

def roots (r : Request) (w : World) : Roots :=
  if h : r.table.ready = true then
    let i := inputs r.table h
    value (initial (fixed i) (plans i) r.advice.aux r.layout) w
  else fun _ => 0

def replace (r : Request) (f : Roots → Header r.table) := {r with fields := f}

theorem localize (r : Request) (f : Roots → Header r.table) (w : World)
    (h : r.fields (roots r w) = f (roots r w)) :
    value (audit r) w = value (audit (replace r f)) w := by
  unfold roots at h
  unfold audit replace installed selector WhirHonestGateVerifier.guard
  dsimp only
  by_cases ok : r.table.ready = true
  · rw [dite_eq_left ok] at h
    let i := inputs r.table ok
    obtain ⟨hp,hq⟩ := picks (fixed i) (plans i) (space i) r.advice r.layout r.fields f w h
    simp only [dite_eq_left ok]
    split
    · unfold WhirHonestSelectedVerifier.audit
      rw [result,result,hp]
    · unfold WhirHonestSelectedVerifier.audit
      rw [result,result,hq]
  · simp only [dite_eq_right ok,ite_self]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamHeaders
