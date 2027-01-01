module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWarmDigest

@[expose] public section
/-! The five Rust transcript constructors must emit the indicated prefix of the initial schedule. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustCalls (Call Value Target)
open HayateRustMir (events Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustFlow (Follows Event Plan Stage)
open HayateRustRun (Line Across Effects)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustTokens (Token)

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Erasure (Base State watch written)
open Logged (Router)
variable {α T : Type} {i j n k l fuel depth : Nat} {a c : Call α}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {ts es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
open HayateRustSeries (flatten)
open HayateRustCalls (Site Expr)
open HayateLocations (Version)
open NativeTranscript (utf8)
open Wire (Bytes)
open HayateRustGkr (multiplicities expanded childName childContext sourceName)
open WhirProofBytes (Index Vec)
open WhirMultiProof (Raw)
open HayateRustRun (Span)
open HayateRustUllbcCall (Request)
open HayateRustAccepted (Surface)
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
open Parents (Nested)
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustUllbcRelocate (push value)
variable {radix : Radix} {other : Other} {b : Bool} {v : Entry}
    {api : Surface} {ys : List Datum} {packet : Datum} {matrix : Vec (Vec Index)}
    {data : Bool → Vec (Vec Index)} {origin middle taken : Heap}
    {r s d len : Nat} {words : LookupTape}
open Caller.Accounting (spent spent_append)
open Caller.Messages (Gap HeaderBlock marks parentTokens marks_append parent_append)
variable {parts : RoleTokens} {ver : Version} {plan : HayateRustFlow.Plan} {label₀ : Bytes}
    {title : String} {tag : Erasure.Note α} {text₀ : Bytes}
    {e : Line α (State α T)} {f : Passage (State α T)} {z : Window}
open HayateRustFlow (Accepts)
variable {idx budget m : Nat} {level : Extent} {st : Erasure.Tape}

def constructorPC : Nat → Nat
  | 2 => 14
  | 4 => 20
  | 7 => 27
  | 10 => 36
  | _ => 38

def constructorCount : Nat → Nat
  | 2 => 5
  | 4 => 4
  | 7 => 3
  | 10 => 2
  | _ => 1

def constructorLetters := [2,4,7,10,11]

def Constructors (machine : Imports (State α T)) :=
  ∀ l ∈ constructorLetters, EmitsAt machine 38 (constructorPC l) (fun _ _ => Warm 0)

theorem build_sequence (path : Accepts (library 38).code es) :
    ∃ l r x y z ret, l ∈ [1,3,5,8,9] ∧ r ∈ constructorLetters ∧
      es = [⟨l,true,x⟩,⟨r,true,y⟩,⟨6,true,z⟩,⟨12,true,ret⟩] := by
  have order := build_order path
  cases order with
  | repeatCall _ h => cases h
  | @advance _ _ l _ x left next =>
    cases next with
    | repeatCall _ h => cases h
    | @advance _ _ r _ y right tail =>
      obtain ⟨z,_,rfl,last⟩ := fixed_next tail
      obtain ⟨ret,_,rfl,done⟩ := fixed_next last
      cases done
      exact ⟨l,r,x,y,z,ret,left,right,rfl⟩

theorem build_constructor (trace : LinkTrace machine point input 38 n es)
    (installed : Constructors machine) (mem : e ∈ es) (valid : e.letter ∈ constructorLetters) :
    Warm 0 (issued n e.data.start e.data.stop) := by
  have hit : Located 38 e.letter (constructorPC e.letter) ∧
      reference (siteHooks 38 (constructorPC e.letter)) ≠ none ∧
      ∃ name, ((library 38).sites e.letter).target = .foreign name := by
    simp only [constructorLetters,List.mem_cons,List.not_mem_nil,or_false] at valid
    rcases valid with h | h | h | h | h <;> rw [h] <;>
      exact ⟨by decide +kernel,by decide,_,rfl⟩
  obtain ⟨loc,real,name,dest⟩ := hit
  have call := trace.foreign _ mem _ _ loc real dest
  obtain ⟨_,_,ok⟩ := call.emitted (installed _ valid)
  exact ok


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
