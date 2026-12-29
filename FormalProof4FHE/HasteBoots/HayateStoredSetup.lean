module
public import FormalProof4FHE.HasteBoots.HayateStoredRows
public import FormalProof4FHE.HasteBoots.HayateSetupReplay

@[expose] public section
/-!
# Verifier preprocessing from stored evaluation tables

Both raw key sections determine the slot hashes and the cache trace.
Their computation on NTT data does not require taking an inverse
transform. The coefficient key is used in the proof of agreement
with the gate statement.
-/
namespace FormalProof4FHE.HasteBoots.HayateStoredSetup

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open WhirMultiProof (Raw)
open HayateStoredKey (Tables read decode)
open HayateStoredRows (rotation switching)
open HayateKeyLevels (Schedule group root)
open HayateKeyCodewords (Rows)
open HayateLayerTrace (call)
open HayatePreprocess (Setup request prepare)
open HayateHashProgram (value bind_value)
open HayateOracleSetup (compute hash)
open HayateSetupBytes (Roots)
open HayateEta (beta)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 22000

variable (w : World) {n r : ℕ} (lift : Bool) (ctx : Digest)
    (size : r < 2^32) (b d : ℕ) (rows : Rows n)

def slots : Roots r :=
  fun i => hash w (HayateKeyGroup.names lift ctx size (root w lift ctx b d rows) i)

theorem bindings (wide : d ≤ b) (depth : b ≤ 32) :
    value w (HayateKeyGroup.program lift ctx size b d rows) =
      slots w lift ctx size b d rows := by
  rw [← HayateKeyCommitments.equal _ _ _ _ _ _ wide depth,
    HayateKeyCommitments.group,bind_value,HayateHashList.result]
  have equal : value w (HayateKeyCommitments.root lift ctx b d rows) =
      root w lift ctx b d rows := (WhirHonestRootProgram.computed w _ _ _).1
  rw [equal]
  rfl

variable (p : Protocol16BlowupProfile) (a : Tables Raw) (s : Schedule)

def setup : Setup :=
  let h := compute w p
  (h,slots w true h.lifted (by decide : 16 < 2^32) (18+beta p) 18 (rotation (read a)),
    slots w false h.plain (by decide : 13 < 2^32) (11+beta p) 11 (switching (read a)))

theorem result : prepare p (decode (read a)) w = setup w p a := by
  have h : beta p ≤ 3 := by cases p <;> decide +kernel
  unfold prepare HayateKeyPair.roots HayateKeyPair.main HayateKeyPair.key
  rw [HayateStoredRows.blind,HayateStoredRows.key,
    bindings _ _ _ _ (18+beta p) _ _ (by omega) (by omega),
    bindings _ _ _ _ (11+beta p) _ _ (by omega) (by omega)]
  rfl

def calls : List Observation :=
  let h := compute w p
  group w s.main s.rotation true h.lifted (by decide) (18+beta p) 18 (rotation (read a)) ++
    group w s.key s.switching false h.plain (by decide) (11+beta p) 11 (switching (read a))

theorem trace :
    HayateKeyLevels.calls w p (decode (read a)) s (compute w p) = calls w p a s := by
  rw [HayateKeyLevels.calls,HayateStoredRows.blind,HayateStoredRows.key]
  rfl

theorem count : (calls w p a s).length = HayateKeyPair.cost p := by
  rw [← trace,HayateKeyLevels.length]

theorem replay {is : List (Fin 8)} {xs : List Observation}
    (h : xs.Perm (is.map (fun i => call w (request p i)) ++ calls w p a s)) :
    HayateSetupReplay.Matches w p (decode (read a)) s is xs := by
  rw [HayateSetupReplay.Matches,trace]
  exact h

end
end FormalProof4FHE.HasteBoots.HayateStoredSetup
