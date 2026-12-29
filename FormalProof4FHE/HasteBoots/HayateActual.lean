module
public import FormalProof4FHE.HasteBoots.HayateFinitePath
public import FormalProof4FHE.HasteBoots.HayateRetries

@[expose] public section
/-!
# The collection of ordinary accepting executions

Form the history collection from the verifier itself. Its
indices are exactly the accepted runs outside the two charged
events. There is no search for an enclosing collection. The
addresses, tape, state and log are determined by the run.
-/
namespace FormalProof4FHE.HasteBoots.HayateActual

open InputIndexedOracle (World)
open HayateByteDomain (D X left)
open HayateXofReader (Verifier run old)
open HayateClean (Work)
open HayateCalls (State tape names)
open HayateObserved (Packet)
open HayateTranscriptCheck (Collection)
open HayateRetries (Break raw)
open WhirMultiProof (Collision)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000

variable {m k r : ℕ} {S P P' B : Type} {prof : Protocol16BlowupProfile}
    (a b : List Bool) (verifier : Verifier m S) (steps : ℕ)
    (init : Work (D m) (X m) B → S) (verify : S → Prop)
    (out : Packet S P P' prof r k)

structure Good where
  world : World
  z : Work (D m) (X m) B
  pass : verify (run verifier world (init z) steps)
  free : ¬ Collision (old verifier world (init z) steps)
  safe : ¬ Break world a b (tape verifier world (init z) steps)

abbrev Case := Good a b verifier steps init verify

def actual (p : Case a b verifier steps init verify) : State m S :=
  (run verifier p.world (init p.z) steps,tape verifier p.world (init p.z) steps)

def log (p : Case a b verifier steps init verify) := old verifier p.world (init p.z) steps

def Decoded := ∀ p : Case a b verifier steps init verify,
  ∃ proof, (out (actual a b verifier steps init verify p).1).2 = some proof

def traces (h : Decoded a b verifier steps init verify out) :
    Collection m (State m S) (Case a b verifier steps init verify) P P' prof r k where
  state := actual a b verifier steps init verify
  log := log a b verifier steps init verify
  tape p := raw p.world
  proof p := (h p).choose

def Ordered := ∀ p : Case a b verifier steps init verify,
  let t := (actual a b verifier steps init verify p).2
  t.length = a.length + b.length ∧ HayateChronology.Seen (log a b verifier steps init verify p)
    (t.map (left m))

theorem chronology (domain : 34 ≤ m) (h : Decoded a b verifier steps init verify out)
    (ok : Ordered a b verifier steps init verify) :
    let c := traces a b verifier steps init verify out h
    ∀ p, HayateChronology.Seen (c.log p) (List.ofFn (left m ∘ names domain 0 a (c.state p)) ++
      List.ofFn (left m ∘ names domain a.length b (c.state p))) := by
  dsimp only [traces]
  intro p
  rw [HayateCalls.segments domain a b _ (ok p).1]
  exact (ok p).2

theorem proof (h : Decoded a b verifier steps init verify out)
    (p : Case a b verifier steps init verify) :
    (out (actual a b verifier steps init verify p).1).2 =
      some ((traces a b verifier steps init verify out h).proof p) :=
  (h p).choose_spec

end
end FormalProof4FHE.HasteBoots.HayateActual
