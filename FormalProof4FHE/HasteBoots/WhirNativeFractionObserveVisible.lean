module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveProtocol

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveVisible
open WhirHonestNativePublic (Trusted)
open WhirHonestStreamDesign (Request)
open WhirConcreteV13Profile (config)
open WhirConcreteV13Protocol (Pair Pads job guarded register prove verify)
open WhirDynamicScript (Salt Slot Reply bit invalid)
open WhirDynamicLocal (Packet packet roots decoder)
open WhirDynamicBinding (matchesPair)
open WhirMultiFeedback (check)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open WhirNativeFractionObserveSubmit (FixedRequest)

variable (t : Trusted) (a : Pads) (p : Pair)

open WhirNativeFractionObserveProtocol (proof decision atPacket test)
open WhirNativeFractionActivationGame (View)

/- The next verification request may depend on the complete local plan.
Only the result of the final projection needs to fit in a public reply. -/
variable (choose : Option Request → Option Request)
    (emit : Salt → Packet → Option Request → Option Reply → A)

def checked (r : Packet) (q : Option Request) (w : World) :=
  (choose q).map fun candidate => test t a p r candidate w

theorem again (r : Packet) (q : Option Request) : Stable (checked t a p choose r q) := by
  intro w
  cases h : choose q with
  | none => simp [checked,h]
  | some x =>
    filter_upwards [decision t a p r x w] with v eq
    simp only [checked,h,Option.map_some,eq]

def observed (s : Salt) (r : Packet) (w : World) :=
  let q := atPacket t a p r w
  emit s r q (checked t a p choose r q w)

theorem after (s : Salt) (r : Packet) : Stable (observed t a p choose emit s r) := by
  intro w
  exact (proof t a p r).bind
    (g := fun q v => emit s r q (checked t a p choose r q v))
    (fun q => (again t a p choose r q).map (emit s r q)) w

def projected (x : Slot) :=
  let q := prove t a p x
  emit x.1 (register t a p x) q ((choose q).map (verify t a p x))

theorem visible : Seen (projected t a p choose emit) := by
  have salt : Seen (fun x : Slot => x.1) :=
    fun s => measurable_fst (measurableSet_singleton s)
  refine WhirMultiObserve.bind salt
    (g := fun s x => observed t a p choose emit s
      (packet t config (job a p) (x.2 s).1) (x.2 s).2) ?_
  intro s
  have setup : Measurable (fun x : Slot => (x.2 s).1) := by fun_prop
  have online : Measurable (fun x : Slot => (x.2 s).2) := by fun_prop
  refine WhirMultiObserve.bind
    (f := fun x : Slot => packet t config (job a p) (x.2 s).1)
    (fun r => setup (WhirDynamicLocal.visible t config (job a p) r))
    (g := fun r x => observed t a p choose emit s r (x.2 s).2) ?_
  exact fun r z => online ((after t a p choose emit s r).seen z)

def observation (output : Salt → Packet → Option Request → Option Reply → Reply) : View Slot :=
  ⟨projected t a p choose output,visible t a p choose output⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveVisible
