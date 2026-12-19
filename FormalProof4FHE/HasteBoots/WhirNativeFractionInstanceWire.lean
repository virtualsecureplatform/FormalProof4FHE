module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceTraffic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceWire
open InputIndexedOracle (World Input)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirMainInner (generator)
open WhirGateLoop (Batch)
open WhirForkVerifier (Wire stage inst Output)
open WhirAuxFork (Parent)
open WhirForkCache (commits)
open WhirMultiplicity (Lookup publicData)
open WhirNativeFractionInstanceGroups (groups)
open WhirHonestWire (wire)
open WhirHonestMasked (update)
open WhirHonestLoop (Run)
open WhirGroupSlots (Table Accepted)
open WhirConcreteV13Profile (profile aux)
open WhirOtp (Memory pad)
noncomputable section

variable {n j : ℕ} (fn : Parent → Lookup n j 11) (par : Parent) (s b e m : Memory)
    (seed : Wire 11) (w : World) (t : Batch 11) (lin root k : K)

local notation "Init" => (generator 17)
local notation "M" => (fun i => pad m (4*i))
local notation "Commit" => commits aux par
local notation "Pub" => publicData aux fn
local notation "Rows" => groups Commit
local notation "L" => fn par

/-- The installed profile has four singleton descriptors and uses
canonical encodings for all four claims. -/
def canonical : Wire 11 := { seed with groups := groups Commit, flags := fun _ _ => false }

def matrix := stage Pub par (wire L s b e lin t.rs t.rho t.zs root seed) t lin root

local notation "D" => matrix fn par s b e seed t lin root
local notation "Base" => canonical par seed

def completed := wire L s b e lin t.rs t.rho t.zs root (update aux Base w Init M D k)
local notation "F" => completed fn par s b e m seed w t lin root k

def sharedInstance := inst Pub par F D k

def program := WhirHonestMasked.generate profile aux fn par s b e Base 9 w Init M

theorem prepare {tab : Table} (h : Accepted Rows tab) :
    WhirProofProgram.prepare (F).groups Commit (F).proof.firstPath.paths.length = .pure (some tab) := by
  change WhirProofProgram.prepare Rows Commit (List.replicate
    (WhirHonestMasked.count Rows) ([] : List Digest)).length = _
  rw [List.length_replicate,WhirNativeFractionInstanceGroups.length]
  exact WhirNativeFractionInstanceGroups.prepared _ h

theorem verified {f : Wire 11} {o : Output 11} {log : List NativeTranscript.Observation}
    (run : Run w (program fn par s b e m seed w) (f,o) log) :
    Run w (WhirForkVerifier.verify profile Pub par f 9) o log ∧
      Accepted Rows o.table ∧ f.groups = Rows := by
  obtain ⟨full,ok,g,_⟩ := WhirHonestMasked.replay profile aux fn par s b e Base 9 w Init M run
  exact ⟨(WhirHonestFork.replay profile aux fn par s b e _ 9 full).1,ok,g⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceWire
