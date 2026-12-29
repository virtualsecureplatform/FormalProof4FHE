module
public import FormalProof4FHE.HasteBoots.HayateStoredSetup
public import FormalProof4FHE.HasteBoots.HayateKeyMatch

@[expose] public section
/-!
# Sampled public-row checks for an evaluation-form key

The assumptions here are on slot metadata, hash observations and
sampled openings. They do not include any full public-row opening
or a separately supplied coefficient key.
-/
namespace FormalProof4FHE.HasteBoots.HayateStoredPins

open InputIndexedOracle (World)
open NativeTranscript (Observation)
open WhirMultiProof (Raw Cache Collision)
open HayateHashProgram (recorded)
open HayateKeyLevels (Schedule)
open HayateStoredSetup (setup calls)
open HayateStoredKey (Tables decode read)
open HayateLayerTrace (call)
open HayatePreprocess (request)
open HayateDigestLog (logged)
open HayateKeyMatch (Matches)
open HayateLocations (Version count)
open HayatePins (Confirmed)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {p : Protocol16BlowupProfile} {k : ℕ} (v : Version) (w : World)
    (t : Tables Raw) (s : Schedule) (db : Cache) (is : List (Fin 8))
    (xs ys : List Observation) (a : HayateAuthenticated.Main p (count v k))
    (c : HayateAuthenticated.Key p k)

theorem confirmed
    (seen : xs.Perm (is.map (fun i => call w (request p i)) ++ calls w p t s))
    (complete : ∀ i, i ∈ is ∨ call w (request p i) ∈ ys)
    (log : ∀ e ∈ xs ++ ys, recorded w (logged db) e) (free : ¬ Collision db)
    (same : Matches v (setup w p t) a c)
    (small : k ≤ 1024) {us vs : List HayateProfiles.Tape}
    (first : a.check.verify db us) (second : (c.check small).verify db vs) :
    Confirmed a.blocks (HayatePcs.mainCode p)
        (HayatePackedBlindKey.pub v k (decode (read t)).blind) db ∧
    Confirmed c.blocks (HayateKey.code p)
        (HayatePackedSwitching.pub v k (decode (read t)).switching) db := by
  have replay := HayateStoredSetup.replay w p t s seen
  have ok := HayateSetupReplay.loaded w p _ s is xs replay (logged db) ys complete log
  rw [← HayateStoredSetup.result] at same
  exact HayateKeyMatch.both v _ a c w db free ok same small first second

end
end FormalProof4FHE.HasteBoots.HayateStoredPins
