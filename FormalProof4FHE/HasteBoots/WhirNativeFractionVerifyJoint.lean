module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyDescriptors
public import FormalProof4FHE.HasteBoots.WhirDynamicLocal

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyJoint
open InputIndexedOracle MeasureTheory
open WhirMultiRead (Tape)
open WhirMultiObserve (branch)
open WhirMultiNative (good)
open WhirMultiComplete (Job)
open WhirMultiHonest (Choice)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirHonestAdaptivePlan (cost)
open OracleProgram (Program)
open WhirDynamicLocal (Packet packet visible)
open WhirNativeFractionVerifyIssued (Issued availableRegistered)
open WhirHonestNativeMaskPrice (registeredLimit registered_le onlineLimit setupRegistered)
open scoped Classical
noncomputable section

variable (t : Trusted) (c : Context) (j : Job) (plan : Packet → Program Choice)

def IssuedFor (p : Packet) (w : World) :=
  ∃ h : good t j.x j.y p.1, Issued (WhirMultiRegistration.install t p.1) j.x j.y p.1.2.2.1
    p.1.2.2.2 c j.mem j.first j.second j.m j.tail j.u h (plan p) w

def missing (p : Packet) := {w | cost (plan p) w ≤ 2^46 ∧ ¬ IssuedFor t c j plan p w}

/-- The online choice may depend on the complete public registration packet.
The bad set below is measurable even when online success is only
controlled in outer measure. -/
def failure (p : Packet) := if good t j.x j.y p.1 then
    toMeasurable law (missing t c j plan p)
  else ∅

theorem onlineRegistered (p : Packet) : law (failure t c j plan p) ≤ registeredLimit := by
  unfold failure
  by_cases valid : good t j.x j.y p.1
  · rw [ite_eq_left valid,measure_toMeasurable]
    refine (measure_mono ?_).trans (availableRegistered (WhirMultiRegistration.install t p.1)
      j.x j.y p.1.2.2.1 p.1.2.2.2 c j.mem j.first j.second j.m j.tail j.u valid (plan p))
    rintro w ⟨low,bad⟩
    exact ⟨low,fun hit => bad ⟨valid,hit⟩⟩
  · rw [ite_eq_right valid,measure_empty]
    exact bot_le

theorem online (p : Packet) : law (failure t c j plan p) ≤ onlineLimit :=
  (onlineRegistered t c j plan p).trans registered_le

theorem jointRegistered :
    (law.prod law) {z : Tape | z.2 ∈ missing t c j plan (packet t c j z.1)} ≤ 1023 / 2^139 := by
  let E := {z : Tape | z.2 ∈ failure t c j plan (packet t c j z.1)}
  have m : MeasurableSet E := by
    apply branch (f := fun z : Tape => packet t c j z.1) (fun p => measurable_fst (visible t c j p))
      (fun p z => z.2 ∈ failure t c j plan p)
    intro p
    apply measurable_snd
    unfold failure
    split
    · exact measurableSet_toMeasurable law _
    · exact MeasurableSet.empty
  have le : (law.prod law) E ≤ registeredLimit := by
    rw [Measure.prod_apply m]
    refine (lintegral_mono (g := fun _ => registeredLimit) ?_).trans (by simp)
    intro u
    exact onlineRegistered t c j plan (packet t c j u)
  let A := {s | ¬ good t j.x j.y (packet t c j s).1}
  have risk : (law.prod law) (A ×ˢ Set.univ) ≤ 1 / 2^460 := by
    rw [Measure.prod_prod,measure_univ,mul_one]
    exact WhirDynamicLocal.risk t c j
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add risk le).trans setupRegistered))
  intro z bad
  by_cases ok : good t j.x j.y (packet t c j z.1).1
  · right
    change z.2 ∈ failure t c j plan (packet t c j z.1)
    rw [failure,ite_eq_left ok]
    exact subset_toMeasurable law _ bad
  · exact .inl ⟨ok,Set.mem_univ _⟩

theorem joint :
    (law.prod law) {z : Tape | z.2 ∈ missing t c j plan (packet t c j z.1)} ≤ 1 / 2^128 :=
  (jointRegistered t c j plan).trans WhirHonestNativeMaskPrice.relaxRegistered

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyJoint
