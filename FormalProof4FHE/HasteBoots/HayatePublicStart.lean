module
public import FormalProof4FHE.HasteBoots.HayateFirstHash
public import FormalProof4FHE.HasteBoots.HayateDriverHistory

@[expose] public section
/-!
# Verifier setup with no externally supplied profile digest

The application chooses a key and a blowup. The first of the eight
parameter hashes initializes the transcript in this very experiment.
The same reply is also used by all subsequent setup computations.
-/
namespace FormalProof4FHE.HasteBoots.HayatePublicStart

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open HayateProfileBytes (app)
open HayatePreprocess (program request cost Setup prepare)
open HayatePreprocessed (State driver actual)
open HayateStatementWords (Key)
open HayateByteDomain (D X)
open HayateCommands (Mode Driver)
open HayateReference (finish)
open HayateArchive (result)
open HayateFinitePath (Reads)
open HayateInspection (histories)
open HayateClean (Work)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 24500

variable {B S : Type} (m : ℕ) (p : Protocol16BlowupProfile) (pk : Key) (d : Setup → Driver S)

def verifier := HayateFirstHash.verifier m app d (cost p)

def start (s : S) := HayateFirstHash.init app (program p pk) s

def id (w : World) : Digest := (HayateOracleSetup.compute w p).profile

theorem first : ∃ f, program p pk = Program.hash (request p 0) f := by
  rw [program,HayateHashList.many,WhirHonestRootProgram.hash,OracleProgram.bind,OracleProgram.bind]
  exact ⟨_,rfl⟩

variable (w : World) (s : S) (steps : ℕ) (limit : 1830 ≤ m)

def run := result (verifier m p d) w (start p pk s) (cost p + steps)

include limit in
theorem equal : run m p pk d w s steps = actual p pk d m w (id p w,s) steps := by
  have budget : 0 < cost p + steps := by unfold cost; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero budget.ne'
  have fit := HayateParameterSizes.fits p limit
  have mem := HayatePreprocess.mem p 0
  obtain ⟨f,hf⟩ := first p pk
  unfold run start actual HayatePreprocessed.load
  rw [hj,hf]
  exact HayateFirstHash.equal m app d (cost p) w (request p 0) f s
    (fit.size _ mem) (fit.plain _ mem) j

variable (init : Work (D m) (X m) B → S) (verify : State S → Prop)

theorem reads :
    Reads (verifier m p d) (cost p + steps) (start p pk ∘ init) (finish verify) :=
  HayateReaderProgram.reads _ _ _ _ (fun h => h)

include limit in
theorem linked :
    histories (verifier m p d) (cost p + steps) (start p pk ∘ init) (finish verify) := by
  rw [HayateDriverHistory.exact]
  intro y z
  change HayateDriverHistory.seen (finish verify) (run m p pk d y (init z) steps)
  rw [equal m p pk d y (init z) steps limit]
  exact HayateDriverHistory.from_commands (cost p + steps) (driver p d) verify y
    (HayatePreprocessed.load p pk (id p y,init z))

end
end FormalProof4FHE.HasteBoots.HayatePublicStart
