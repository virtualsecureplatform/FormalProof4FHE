module
public import FormalProof4FHE.HasteBoots.HayateCommandSecurity

@[expose] public section
/-!
# A local record for evaluating the compact verification predicate

Store the input and first 4,608 bytes of each actual query reply.
The new state is private to the final check. The verifier can
continue reading as far as it needs at each step.
-/
namespace FormalProof4FHE.HasteBoots.HayateArchive

open InputIndexedOracle (Input World shake block)
open NativeRootMessage (Digest)
open HayateXofReader (Stream Verifier run old)
open HayateWire (Bounded contents)
open HayateByteDomain (D X left right marked bytes)
open HayateDomains (challenge)
open HayateProfiles (Tape)
open HayateCalls (record tape)
open HayateRetries (raw)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 21000

abbrev Book (n : ℕ) := List (Bounded n × Tape)
abbrev State (n : ℕ) (S : Type) := S × Book n

variable {n : ℕ} {S Z : Type}

def page (a : Stream) : Tape := fun j => a j.val

def save : Option (Bounded n) → Option Stream → Book n
  | some x, some a => [(x,page a)]
  | _, _ => []

def calls (b : Book n) : List (D n) := b.flatMap fun e => record (some e.1)

def lookup (b : Book n) (x : Input) : Option Tape :=
  (b.find? (fun e => decide (contents e.1 = x))).map Prod.snd

def table (b : Book n) (d : D n) : Tape := (lookup b (left n d)).getD 0

def cache (b : Book n) (x : Input) : Option Digest :=
  if challenge x then none else (lookup b x).map fun t => (HayateRandomTape.split t).1

variable (v : Verifier n S) (w : World) (s : S) (j : ℕ)

def capture : Verifier n (State n S) where
  ask i z := v.ask i z.1
  advance i z a := (v.advance i z.1 a,z.2 ++ save (v.ask i z.1) a)

def boot (init : Z → S) : Z → State n S := fun z => (init z,[])

def result := run (capture v) w (s,[]) j
def book := (result v w s j).2

theorem value : (result v w s j).1 = run v w s j := by
  unfold result
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [run,run]
    rw [← ih]
    rfl

theorem next :
    book v w s (j+1) = book v w s j ++
      save (v.ask j (run v w s j)) ((v.ask j (run v w s j)).map (fun x => shake w (contents x))) := by
  rw [← value v w s j]
  rfl

theorem list : calls (book v w s j) = tape v w s j := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [next,calls,List.flatMap_append,tape,← ih]
    cases v.ask i (run v w s i) with
    | none => rfl
    | some x => simp [save,calls]

theorem same : tape (capture v) w (s,[]) j = tape v w s j := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [tape,tape,ih,← value v w s i]
    rfl

theorem entry (a : Bounded n) (t : Tape) :
    (a,t) ∈ book v w s j ↔ t = page (shake w (contents a)) ∧
      ∃ i < j, v.ask i (run v w s i) = some a := by
  induction j with
  | zero => simp [book,result,run]
  | succ i ih =>
    rw [next,List.mem_append,ih]
    have one : (a,t) ∈ save (v.ask i (run v w s i))
        ((v.ask i (run v w s i)).map (fun x => shake w (contents x))) ↔
        t = page (shake w (contents a)) ∧ v.ask i (run v w s i) = some a := by
      cases v.ask i (run v w s i) with
      | none => simp [save]
      | some u =>
        simp only [save,Option.map_some,List.mem_singleton,Prod.mk.injEq,Option.some.injEq]
        constructor
        · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
        rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
    rw [one,← and_or_left]
    exact and_congr_right fun _ => ⟨by
      rintro (⟨k,h,e⟩|e)
      · exact ⟨k,by omega,e⟩
      exact ⟨i,by omega,e⟩,
      by
        rintro ⟨k,h,e⟩
        by_cases q : k = i
        · exact .inr (q ▸ e)
        exact .inl ⟨k,by omega,e⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateArchive
