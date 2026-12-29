module
public import FormalProof4FHE.HasteBoots.HayateObserved
public import FormalProof4FHE.HasteBoots.HayateByteDomain

@[expose] public section
/-!
# Classical verification at bounded byte strings

The verifier supplies an input and receives the first 4608
SHAKE bytes. Its call interface does not supply a role, tree
or domain tag. Every digest logged by the instrumentation is
the first 64 bytes at an actual input.
-/
namespace FormalProof4FHE.HasteBoots.HayateByteCalls

open InputIndexedOracle (Input World block)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateByteDomain (D X union bytes left right)
open HayateWire (Bounded contents)
open HayateAfter (Machine)
open HayateJournal (State result)
open HayateDatabase (cache)
open HayateRecheck (table)
open HayateScript (Script)
open HayatePresentation (View)
open HayateInstructions (Request)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 23000

structure Verifier (n : ℕ) (S : Type) where
  ask : ℕ → S → Option (Bounded n)
  advance : ℕ → S → Option Tape → S

variable {n : ℕ} {S P A : Type} {bs : List Bool} {play : P → Script A bs}

structure Parser (n : ℕ) (S : Type) (v : View play) where
  name : S → Fin bs.length → D n
  decode : Fin bs.length → (Input → Tape) → Input → Request v.Data

def Parser.source {v : View play} (a : Parser n S v) : HayateByteReader.Source (D n) S v :=
  ⟨left n,a.name,a.decode⟩

def tapes (n : ℕ) := HayateLaw.table (bytes n)

variable (u : Verifier n S) (w : World) (s : S) (j : ℕ)

def machine : Machine (D n) (X n) S where
  ask i z := (u.ask i z).map (union n).symm
  advance := u.advance

def run : ℕ → S
  | 0 => s
  | i+1 => let z := run i
           u.advance i z ((u.ask i z).map (fun x => block w (contents x) 0 (576*8)))

def final := result (machine u) (tapes n w) s j

theorem equal : HayateAfter.run (machine u) (tapes n w) s j = run u w s j := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [HayateAfter.run,run,ih]
    simp only [machine,Option.map_map]
    congr 1
    apply congrArg (fun f => (u.ask i (run u w s i)).map f)
    funext x
    rw [Function.comp_apply,tapes,HayateLaw.whole]
    change block w (contents ((union n) ((union n).symm x))) _ _ = _
    rw [Equiv.apply_symm_apply]

theorem faithful : (final u w s j).1 = run u w s j :=
  (HayateJournal.same _ _ _ _).trans (equal _ _ _ _)

theorem request (x : X n) :
    (machine u).ask j (HayateAfter.run (machine u) (tapes n w) s j) = some (.inr x) ↔
      u.ask j (run u w s j) = some x.val := by
  rw [equal]
  change (u.ask j (run u w s j)).map (union n).symm = _ ↔ _
  cases u.ask j (run u w s j) with
  | none => simp
  | some a => simp only [Option.map_some,Option.some.injEq,Equiv.symm_apply_eq]; rfl

def old := cache (right n) (table (final u w s j).2)

theorem available (x : X n) :
    old u w s j (right n x) = some (block w (right n x) 0 64) ↔
      ∃ i < j, u.ask i (run u w s i) = some x.val := by
  have d : HayateJournal.digest (tapes n w) x = block w (right n x) 0 64 :=
    HayateLaw.digest (bytes n) w (.inr x)
  rw [old,HayateDatabase.atKey,← d,final,HayateJournal.available]
  simp only [request]

theorem no_other {x : Input} {v : Digest} (h : old u w s j x = some v) :
    ¬ HayateDomains.challenge x ∧ v = block w x 0 64 ∧
    ∃ i < j, ∃ a, u.ask i (run u w s i) = some a ∧ contents a = x := by
  obtain ⟨a,rfl,hx⟩ := (HayateDatabase.entry _ _ _ _).mp h
  have agrees := HayateRecheck.extends_log (right n) (final u w s j).2
    (HayateJournal.consistent (machine u) (tapes n w) s j)
  have hv := agrees _ _ h
  rw [HayateDatabase.atKey] at hv
  have eq : v = block w (right n a) 0 64 := (Option.some.inj hv.symm).trans
    (HayateLaw.digest (bytes n) w (.inr a))
  obtain ⟨i,hi,e⟩ := (available u w s j a).mp (eq ▸ h)
  exact ⟨a.property,eq,i,hi,a.val,e,rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateByteCalls
