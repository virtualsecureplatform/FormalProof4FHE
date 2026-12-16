module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSchemaKeys
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSeparated

@[expose] public section
/-! Count only realized entry and header choices within each accepting schema and verifier setting. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSchemaRisk
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirHonestStreamAdvice (Advice)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
noncomputable section

open MeasureTheory
open WhirHonestStreamSchemaKeys
open WhirHonestStreamAlternatives (requests memberRequest)
open WhirHonestStreamRouting (program)
open WhirHonestStreamEntryWidth (widthOn transferOn)
open WhirHonestStreamHeaderRisk (failure)
open WhirHonestStreamVerdict (loss risk)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)
open scoped Classical

variable {X : Type} (p : Program X) (route : X → Request)

def live := (requests p route).filter fun b =>
  ∃ w, route (value p w) = b ∧ value (program p route) w ≠ none

def keys := (live p route).image key

theorem member (w : World) (hit : value (program p route) w ≠ none) :
    key (route (value p w)) ∈ keys p route :=
  Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨memberRequest p route w,w,rfl,hit⟩,rfl⟩

theorem existsAnchor (j : ↥(keys p route)) :
    ∃ c : Anchor, key c.b = j.val := by
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp j.property
  obtain ⟨_,w,rfl,hit⟩ := Finset.mem_filter.mp hb
  rw [program,result] at hit
  exact ⟨⟨_,ready _ w hit⟩,eq⟩

def anchor (j : ↥(keys p route)) := (existsAnchor p route j).choose

theorem grouped (j : ↥(keys p route)) : key (anchor p route j).b = j.val :=
  (existsAnchor p route j).choose_spec

def keep (c : Anchor) (x : X) := (route x).table.ready = true ∧ key (route x) = key c.b

def width (c : Anchor) :=
  widthOn p c.s c.b.advice c.b.layout c.b.install
    (fun x => (payload c (route x)).1) (fun x => (payload c (route x)).2) (keep route c)

def count := ∑ j : ↥(keys p route), width p route (anchor p route j)

def normalized (c : Anchor) (x : X) :=
  assemble c.s c.b.advice c.b.layout c.b.install (payload c (route x))

theorem replay (c : Anchor) (w : World) (h : keep route c (value p w)) :
    value (program p route) w = value (program p (normalized route c)) w := by
  rw [program,result,program,result]
  exact normalize c _ h.1 h.2 w

theorem transfer (bad : Fixed → World → Prop) (ε : ENNReal)
    (bound : ∀ b, law (failure bad (audit b)) ≤ ε) :
    law (failure bad (program p route)) ≤ count p route * ε := by
  let e := fun c : Anchor =>
    {w | keep route c (value p w)} ∩ failure bad (program p (normalized route c))
  have le (c : Anchor) : law (e c) ≤ width p route c * ε :=
    transferOn p c.s c.b.advice c.b.layout c.b.install
      (fun x => (payload c (route x)).1) (fun x => (payload c (route x)).2)
      (keep route c) bad ε bound
  refine (measure_mono ?_).trans ((measure_iUnion_le fun j => e (anchor p route j)).trans ?_)
  · rintro w ⟨u,hit,no⟩
    have ok := Option.ne_none_iff_exists'.mpr ⟨u,hit⟩
    let j : ↥(keys p route) := ⟨_,member p route w ok⟩
    have h : keep route (anchor p route j) (value p w) := by
      rw [program,result] at ok
      exact ⟨ready _ w ok,(grouped p route j).symm⟩
    exact Set.mem_iUnion.mpr ⟨j,h,u,(replay p route _ w h).symm.trans hit,no⟩
  rw [tsum_fintype,count,Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => le (anchor p route j)

theorem statement : law (loss (program p route)) ≤ count p route * (1 / 2^78) :=
  transfer p route (fun u w => w ∈ WhirStatement.violation (compiled u)) _ risk

theorem output : law (event (program p route) incorrect) ≤ count p route * (1 / 2^81) :=
  transfer p route (fun u _ => incorrect u) _ WhirHonestStreamSeparated.wrong

theorem certificate :
    ∃ e : Set World, law e ≤ count p route * (1 / 2^78) ∧ ∀ w ∉ e, ∀ u,
      value (program p route) w = some u → WhirHonestStreamSemantic.certified (compiled u) w := by
  refine ⟨_,statement p route,?_⟩
  intro w safe u hit
  rw [program,result] at hit
  refine WhirHonestStreamVerdict.certified _ u w hit ?_
  rintro ⟨v,h,bad⟩
  exact safe ⟨v,by rw [program,result]; exact h,bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSchemaRisk
