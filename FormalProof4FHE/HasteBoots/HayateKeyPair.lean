module
public import FormalProof4FHE.HasteBoots.HayateKeySections

@[expose] public section
/-!
# Computing the two key groups with the verifier oracle

The 96 rotation rows and 13 switching rows are taken from the same
public key as the gate certificates. The tree contexts are the lifted
and plain WHIR replies of the parameter prefix.
-/
namespace FormalProof4FHE.HasteBoots.HayateKeyPair

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirMultiProof (Cache)
open HayateHashProgram (value trace Fits Loaded bind_value bind_trace bind_fit bind_loaded)
open HayateOracleSetup (Answers Keys compute)
open HayateDigestLog (logged)
open HayateSetupBytes (Roots)
open HayateEta (beta)
open HayateStatementWords (Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1850000
set_option maxRecDepth 25000

variable (p : Protocol16BlowupProfile) (pk : Key) (a : Answers)

def main : Program (Roots 16) :=
  HayateKeyGroup.program true a.lifted (by decide) (18+beta p) 18
    (HayatePackedBlindKey.words pk.blind)

def key : Program (Roots 13) :=
  HayateKeyGroup.program false a.plain (by decide) (11+beta p) 11
    (HayatePackedSwitching.words pk.switching)

def program : Program Keys :=
  OracleProgram.bind (main p pk a) fun first =>
  OracleProgram.bind (key p pk a) fun second =>
  .pure (first,second)

def cost := HayateKeyGroup.cost (18+beta p) 16 + HayateKeyGroup.cost (11+beta p) 13

variable (w : World)

def roots : Keys := (value w (main p pk a),value w (key p pk a))

theorem result : value w (program p pk a) = roots p pk a w := by
  rw [program,bind_value,bind_value]
  rfl

theorem count : (trace w (program p pk a)).length = cost p := by
  rw [program,bind_trace,bind_trace,List.length_append,List.length_append,main,key,
    HayateKeyGroup.count,HayateKeyGroup.count]
  rfl

theorem fits {m : ℕ} (h : 1830 ≤ m) : Fits w (program p pk a) m := by
  rw [program,bind_fit,bind_fit,main,key]
  exact ⟨HayateKeyGroup.fits _ _ _ _ _ _ _ (by omega) (by omega),
    HayateKeyGroup.fits _ _ _ _ _ _ _ (by omega) (by omega),
    fun _ h => (List.not_mem_nil h).elim⟩

theorem split {db : Cache} (h : Loaded w (program p pk a) (logged db)) :
    Loaded w (main p pk a) (logged db) ∧ Loaded w (key p pk a) (logged db) := by
  rw [program,bind_loaded,bind_loaded] at h
  exact ⟨h.1,h.2.1⟩

end
end FormalProof4FHE.HasteBoots.HayateKeyPair
