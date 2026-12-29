module
public import FormalProof4FHE.HasteBoots.HayateMeterRun

@[expose] public section
/-!
# Enforcing the public call budget

The proof driver keeps a single natural counter. The verifier
adds the preprocessing cost and any extra reserved requests at
the end. On an ordinary accepted execution this check compares
against the actual number of calls, including all duplicates.
-/
namespace FormalProof4FHE.HasteBoots.HayateMetered

open InputIndexedOracle (World)
open HayateStatementWords (Key)
open HayatePreprocess (cost prepare Setup)
open HayatePublicStart (verifier start run)
open HayateProfileBytes (app)
open HayateCommands (Driver)
open HayateCommandRun (begin)
open HayateMeter (counted tag)
open HayateQueryEvents (Within)
open HayateQueryLog (count)
open HayateReference (finish)
open HayatePreprocessed (State)
open HayateArchive (book)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 23500

variable {S Z : Type} (m : ℕ) (p : Protocol16BlowupProfile) (pk : Key)
    (d : Setup → Driver S) (w : World) (s : S) (steps : ℕ) (limit : 1830 ≤ m)

local notation "hdr" => HayatePublicStart.id p w
local notation "proof" => HayateCommands.verifier m (d (prepare p pk w))
local notation "root" => verifier m p d
local notation "beginAt" => begin app (hdr,s)
local notation "setup" => prepare p pk w

def driver (d : Setup → Driver S) : Setup → Driver (ℕ × S) := counted ∘ d

def init (f : Z → S) (z : Z) := ((0 : ℕ),f z)

def drop (z : State (ℕ × S)) : State S := (z.1,z.2.2)

def check (extra : ℕ) (verify : State S → Prop) (z : State (ℕ × S)) :=
  (cost p + extra) + z.2.1 ≤ 2^40 ∧ verify (drop z)

local notation "meter" => verifier m p (driver d)
local notation "now" => start p pk (0,s)

include limit

theorem same :
    count meter w now (cost p + steps) = count root w (start p pk s) (cost p + steps) := by
  rw [HayateCallBudget.total m p pk (driver d) w (0,s) steps limit,
    HayateCallBudget.total m p pk d w s steps limit]
  exact congrArg (cost p + ·) (congrArg List.length (HayateMeterRun.log m w (d setup) beginAt steps))

theorem accepts (extra : ℕ) (verify : State S → Prop) :
    finish (check p extra verify) (HayateXofReader.run meter w now (cost p + steps)) ↔
      count root w (start p pk s) (cost p + steps) + extra ≤ 2^40 ∧
      finish verify (HayateXofReader.run root w (start p pk s) (cost p + steps)) := by
  rw [HayateCallBudget.accepts m p pk (driver d) w (0,s) steps limit,
    HayateCallBudget.total m p pk d w s steps limit,
    HayateCallBudget.accepts m p pk d w s steps limit,
    Nat.add_right_comm (cost p) (count proof w beginAt steps) extra]
  exact HayateMeterRun.accepts m w (d setup) beginAt steps
    (fun z => verify (.pure setup,z)) (cost p + extra) _

theorem within (f : Z → S) (extra : ℕ) (verify : State S → Prop) :
    Within meter (cost p + steps) (2^40) (start p pk ∘ init f) (finish (check p extra verify)) := by
  intro world z ok
  have bound := ((accepts m p pk d world (f z) steps limit extra verify).mp ok).1
  change count meter world (start p pk (0,f z)) _ ≤ _
  rw [same m p pk d world (f z) steps limit]
  exact (Nat.le_add_right _ _).trans bound

end
end FormalProof4FHE.HasteBoots.HayateMetered
