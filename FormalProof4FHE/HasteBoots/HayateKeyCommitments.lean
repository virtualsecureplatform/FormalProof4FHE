module
public import FormalProof4FHE.HasteBoots.HayateKeyEvaluation
public import FormalProof4FHE.HasteBoots.HayatePublicTrace

@[expose] public section
/-!
# Public-key setup using scalar transform codewords

The polynomial definition and the butterfly construction supply
the same raw inputs to both group trees. They induce identical
oracle programs, including their slot hashes and parameter calls.
-/
namespace FormalProof4FHE.HasteBoots.HayateKeyCommitments

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open WhirHonestRootProgram (reduce up)
open OracleProgram (Program)
open HayateKeyCodewords (Rows)
open HayateKeyEvaluation (reference)
open HayateKeyGroup (names)
open HayatePreprocess (Setup answers request)
open HayateSetupBytes (Roots)
open HayateOracleSetup (Answers Keys)
open HayateStatementWords (Key)
open HayateHashList (many)
open HayateEta (beta)
open HayateCommands (Driver)
open HayateProfileBytes (app)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 21000

theorem congruent (d l : ℕ) (f g : ℕ → Program Digest)
    (same : ∀ i < 2^d, f i = g i) : reduce d l f = reduce d l g := by
  induction d generalizing l f g with
  | zero => exact same _ (by decide)
  | succ d ih =>
    rw [reduce,reduce]
    apply ih
    intro i hi
    rw [pow_succ] at same
    rw [up,up,same (2*i) (by omega),same (2*i+1) (by omega)]

variable {n r : ℕ} (lift : Bool) (ctx : Digest) (size : r < 2^32)
    (b d : ℕ) (rows : Rows n)

def root := HayateTreePage.tree lift ctx (reference b d rows) b

def group : Program (Roots r) :=
  OracleProgram.bind (root lift ctx b d rows) (fun t => many (names lift ctx size t))

theorem equal (wide : d ≤ b) (depth : b ≤ 32) :
    group lift ctx size b d rows = HayateKeyGroup.program lift ctx size b d rows := by
  have eq : root lift ctx b d rows = HayateKeyGroup.root lift ctx b d rows := by
    unfold root HayateKeyGroup.root HayateTreePage.tree WhirHonestRootProgram.program
    apply congruent
    intro i hi
    rw [HayateKeyEvaluation.same b d rows wide depth i hi]
  rw [group,eq]
  rfl

variable (p : Protocol16BlowupProfile) (pk : Key)

def keys (a : Answers) : Program Keys :=
  OracleProgram.bind (group true a.lifted (by decide : 16 < 2^32) (18+beta p) 18
    (HayatePackedBlindKey.words pk.blind)) fun first =>
  OracleProgram.bind (group false a.plain (by decide : 13 < 2^32) (11+beta p) 11
    (HayatePackedSwitching.words pk.switching)) fun second =>
  .pure (first,second)

theorem groups (a : Answers) : keys p pk a = HayateKeyPair.program p pk a := by
  have h : beta p ≤ 3 := by cases p <;> decide +kernel
  simp only [keys,equal _ _ _ (18+beta p) 18 _ (by omega) (by omega),
    equal _ _ _ (11+beta p) 11 _ (by omega) (by omega)]
  rfl

def program : Program Setup :=
  OracleProgram.bind (many (request p)) fun ds =>
  OracleProgram.bind (keys p pk (answers ds)) fun ks =>
  .pure (answers ds,ks)

theorem same : program p pk = HayatePreprocess.program p pk := by
  simp only [program,groups]
  rfl

theorem recorded {S : Type} (m : ℕ) (d : Setup → Driver S)
    (w : World) (s : S) (limit : 1830 ≤ m) :
    (HayateArchive.book (HayatePublicStart.verifier m p d) w (HayatePublicStart.start p pk s)
      (HayatePreprocess.cost p)).map HayateSetupTrace.entry =
        HayateHashProgram.trace w (program p pk) := by
  rw [same]
  exact HayatePublicTrace.exact m p pk d w s limit

end
end FormalProof4FHE.HasteBoots.HayateKeyCommitments
