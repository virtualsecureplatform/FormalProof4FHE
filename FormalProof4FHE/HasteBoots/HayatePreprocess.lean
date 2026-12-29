module
public import FormalProof4FHE.HasteBoots.HayateKeyPair

@[expose] public section
/-!
# A complete preprocessing program for the two public key groups

Its input is the key and the blowup profile. Both trees and every
slot identifier depend on this execution's byte oracle. The work
bound includes the eight parameter calls and all tree hashes.
-/
namespace FormalProof4FHE.HasteBoots.HayatePreprocess

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirMultiProof (Cache)
open HayateHashList (many)
open HayateHashProgram (value trace Fits Loaded bind_value bind_trace bind_fit bind_loaded)
open HayateOracleSetup (Answers Keys compute)
open HayateParameterBytes (inputs)
open HayateDigestLog (logged)
open HayateSetupBytes (Roots)
open HayateStatementWords (Key)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

abbrev Setup := Answers × Keys

def answers (v : Roots 8) : Answers :=
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7⟩

variable (p : Protocol16BlowupProfile) (pk : Key)

def request : Fin 8 → Input := (inputs p).get

def program : Program Setup :=
  OracleProgram.bind (many (request p)) fun ds =>
  OracleProgram.bind (HayateKeyPair.program p pk (answers ds)) fun keys =>
  .pure (answers ds,keys)

def cost := 8 + HayateKeyPair.cost p

theorem counts :
    cost .b2_unitCol = 1056803 ∧ cost .b4_unitCol = 2113571 ∧ cost .b8_unitCol = 4227107 := by
  decide +kernel

theorem bound : cost p ≤ 4227107 := by cases p <;> decide +kernel

variable (w : World)

def prepare : Setup := (compute w p,HayateKeyPair.roots p pk (compute w p) w)

theorem parameters :
    answers (value w (many (request p))) = compute w p := by
  rw [HayateHashList.result]
  rfl

theorem result : value w (program p pk) = prepare p pk w := by
  rw [program,bind_value,bind_value,parameters,HayateKeyPair.result]
  rfl

theorem count : (trace w (program p pk)).length = cost p := by
  rw [program,bind_trace,bind_trace,List.length_append,List.length_append,
    HayateHashList.length,HayateKeyPair.count]
  rfl

theorem mem (i : Fin 8) : request p i ∈ inputs p := List.get_mem _ _

theorem fits {m : ℕ} (h : 1830 ≤ m) : Fits w (program p pk) m := by
  rw [program,bind_fit,bind_fit]
  have pref := HayateParameterSizes.fits p h
  exact ⟨HayateHashList.fits _ _ _ (fun i => ⟨pref.size _ (mem p i),pref.plain _ (mem p i)⟩),
    HayateKeyPair.fits _ _ _ _ h,fun _ h => (List.not_mem_nil h).elim⟩

theorem loaded {db : Cache} (h : Loaded w (program p pk) (logged db)) :
    (∀ i, db (request p i) = some (HayateOracleSetup.hash w (request p i))) ∧
    Loaded w (HayateKeyPair.main p pk (compute w p)) (logged db) ∧
    Loaded w (HayateKeyPair.key p pk (compute w p)) (logged db) := by
  rw [program,bind_loaded,bind_loaded,parameters] at h
  refine ⟨?_,HayateKeyPair.split p pk _ w h.2.1⟩
  intro i
  have eq := HayateHashList.seen w _ _ h.1 i
  rw [HayateHashList.result] at eq
  exact eq

end
end FormalProof4FHE.HasteBoots.HayatePreprocess
