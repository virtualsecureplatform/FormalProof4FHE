module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteCharges

@[expose] public section
/-! Charge every main column and its bound root, including repeated physical groups. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteCost
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (shared)
open WhirHonestCompleteTree (guardCost weaken eachCost verifyCost)
open WhirHonestCompleteRound (series)
open WhirHonestStageRisk (seqCost scalarCost)
open WhirHonestCompleteCharges (charge segment opening last)
open WhirMainWire (Wire first verify Cursor)
open WhirMainChecks (group columns batch)
open WhirLiftCache (Groups)
open WhirMainColumns (Columns)
open WhirStageReader (Spec Message)
open WhirMainInner (Readers)
open WhirVeilWire (blocks)
open NativeBabyBearLookupLogBudget (Entries)
open scoped Classical
noncomputable section

variable {S R : Type} {q g m p r : ℕ} (w : World) (ctx pr : Digest) (fuel : ℕ)
    (G : Groups m r) (c : Columns G) (key : Input)

theorem groupCost (i : Fin m) : Entries (group G c key i) w 2121 := by
  have le := WhirVeilWire.cap key
  unfold WhirVeilWire.count at le
  unfold group
  apply seqCost (u := 1) (v := 2120) w (by exact le_rfl)
  intro
  exact guardCost _ (weaken _ (verifyCost _ _ _ _ _ _ _) (by omega))

theorem columnCost (root : Digest) :
    Entries (columns G c ctx root key) w (m*2121+2120) := by
  have le := WhirVeilWire.cap key
  unfold WhirVeilWire.count at le
  unfold columns
  have h := eachCost w _ (List.finRange m) _ (groupCost w G c key)
  rw [List.length_finRange] at h
  exact seqCost w h fun _ => weaken _ (verifyCost _ _ _ _ _ _ _) (by omega)

private theorem batchCost (root : Digest) (pre : Input) (tail : Fin 228 → K)
    (v : WhirVeilWire.Proof key) (quot : Fin 227 → WhirMultiProof.Quartic) :
    Entries (batch pr fuel G c ctx root key pre tail v quot) w ((m*2121+2120)+(fuel+3)) := by
  unfold batch
  apply seqCost (v := fuel+3) _ (columnCost _ _ _ _ _ _)
  intro
  exact seqCost (v := 0) _ (scalarCost _ _ _ _ _) fun _ => guardCost _ (Entries.pure _ _ _)

variable (grind : g = 17 ∨ g = 18) (base : Readers S R q)
    (spec : Spec p r) (msg : Message spec) (data : Wire G)

def start (fuel m : ℕ) := charge fuel 1 + ((m*2121+2120) + (fuel+3))

private theorem zeroTail {A B : Type} {p : WhirForkExecution.Check A}
    {f : A → WhirForkExecution.Check B} {u : ℕ} (h : Entries p w u)
    (k : ∀ i, Entries (f i) w 0) : Entries (WhirForkExecution.next p f) w u :=
  seqCost (v := 0) w h k

theorem firstCost (e : WhirMainFold.Edge S R q 19 1 17 106 g) :
    Entries (first ctx fuel pr spec msg G data e) w (start fuel m) := by
  unfold first WhirForkExecution.guard start
  split
  · apply seqCost _ (segment _ _ _ _ _ _ _)
    intro
    exact zeroTail w (batchCost w ctx pr fuel G data.columns _ data.tree _ _ _ _) fun _ => Entries.pure _ _ _
  · exact Entries.pure _ _ _

def price (fuel m : ℕ) := start fuel m + (charge fuel 4 + 16*106 +
  (charge fuel 4 + 14*59 + (3*(fuel+3) + (5+13*39))))

theorem formula (f n : ℕ) : price f n = n*2121 + 19*(f+3) + 5169 := by
  unfold price start charge
  ring

theorem total :
    Entries (verify ctx fuel pr grind base spec msg G data) (shared w) (price fuel m) := by
  unfold verify price
  apply seqCost _ (firstCost _ _ _ _ _ _ _ _ _)
  intro
  apply seqCost _ (opening _ _ _ _ _ _ _ _)
  intro
  apply seqCost _ (opening _ _ _ _ _ _ _ _)
  intro
  unfold WhirMainWire.last
  apply seqCost _ (series _ _ _ _ _ _ _ _ _)
  intro
  exact last _ _ _ _ _ _ _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteCost
