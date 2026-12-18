module
public import FormalProof4FHE.HasteBoots.WhirDynamicLocal
public import FormalProof4FHE.HasteBoots.WhirDynamicFiber

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicScript
open MeasureTheory InputIndexedOracle
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirMultiRegistration (Public install)
open WhirMultiNative (good verifier)
open WhirMultiComplete (Job loss)
open WhirMultiHonest (Choice)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirHonestAdaptivePlan (cost value)
open WhirMultiInteraction (Strategy succeeds view)
open WhirMultiService (work)
open OracleProgram (Program)
open scoped Classical
noncomputable section
open WhirDynamicLocal (publish outage decoder packet Packet)

open WhirHonestStreamDesign (Request)
open WhirMultiFeedback (check)
open WhirHonestStreamEightyPublic (correct)
open WhirMultiInteraction (Budget)
open ProbabilityTheory

abbrev Salt := Fin (2^256)
abbrev Bank := Salt → Tape
abbrev Slot := Salt × Bank

def coins : Measure Salt := uniformOn Set.univ
instance : IsProbabilityMeasure coins := by unfold coins; infer_instance
def banks : Measure Bank := WhirDynamicFiber.iid (law.prod law) (2^256)
instance : IsProbabilityMeasure banks := by unfold banks WhirDynamicFiber.iid; infer_instance
def dist := coins.prod banks
instance : IsProbabilityMeasure dist := by unfold dist; infer_instance

theorem guess (s : Salt) : coins {s} = 1 / 2^256 := by
  rw [coins,uniformOn_univ,Measure.count_singleton,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

abbrev Plan := Salt → Packet → Program Choice
inductive Op where
  | query (s : Salt) (tag : Bool) (p : Program Input)
  | register (j : Job) (plan : Plan)
  | submit (a : Request)

abbrev Reply := Input ⊕ (Salt × Packet) ⊕ Bool ⊕ Unit
def bytes (x : Input) : Reply := .inl x
def issued (s : Salt) (p : Packet) : Reply := .inr (.inl (s,p))
def bit (b : Bool) : Reply := .inr (.inr (.inl b))
def invalid : Reply := .inr (.inr (.inr ()))

inductive Script where
  | stop
  | step (a : Op) (next : Reply → Script)

variable (t : Trusted) (c : Context)

def after (s : Salt) (z : Bank) (v : WhirMultiCompose.Verifier) : Script → Budget → Prop
  | .stop, _ => False
  | .step (.query r tag p) f, B =>
    let w := view (z r) tag
    after s z v (f (bytes (value p w))) (if r = s then
      fun q k n => B (cost p w + q) k n else B)
  | .step (.register _ _) f, B => after s z v (f invalid) B
  | .step (.submit a) f, B =>
    let b := value (check v.profile v.parse a) (z s).2
    let k := cost (check v.profile v.parse a) (z s).2
    if b = true ∧ ¬ correct a.table then B 0 k 1
    else after s z v (f (bit b)) fun q l n => B q (k+l) (n+1)

/-- Count every premature probe, including probes of unselected salts.
An unregistered slot has no verifier. Registration is single-assignment. -/
def before (z : Slot) (W : ℕ) : Script → ℕ → Prop
  | .stop, _ => False
  | .step (.query r tag p) f, k =>
    0 < k ∧ (r = z.1 ∨ before z W (f (bytes (value p (view (z.2 r) tag)))) (k-1))
  | .step (.submit _) f, k => before z W (f invalid) k
  | .step (.register j plan) f, _ =>
    let p := packet t c j (z.2 z.1).1
    outage t c j p.1 (plan z.1 p) (z.2 z.1).2 ∨
      after z.1 z.2 (decoder t c j p.1) (f (issued z.1 p)) (work W)

end
end FormalProof4FHE.HasteBoots.WhirDynamicScript
