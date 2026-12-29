module
public import FormalProof4FHE.HasteBoots.HayateKeyLevels

@[expose] public section
/-!
# Accounting for repeated or deferred parameter hashes

The key tree and slot calls may be interleaved with any number
of parameter calls. A parameter that was deferred can be supplied
by a later read from the same world. This is a statement about
the final cache and the number of calls. It does not rearrange
the proof transcript or a challenge-dependent computation.
-/
namespace FormalProof4FHE.HasteBoots.HayateSetupReplay

open InputIndexedOracle (World)
open NativeTranscript (Observation)
open HayateHashProgram (trace recorded permitted Loaded)
open HayateLayerTrace (call)
open HayateKeyLevels (Schedule params calls)
open HayatePreprocess (request program cost)
open HayateOracleSetup (compute)
open HayateStatementWords (Key)
open HayateDigestLog (Test)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 20000

variable (w : World) (p : Protocol16BlowupProfile) (pk : Key) (s : Schedule)
    (is : List (Fin 8)) (history : List Observation)

def Matches :=
  history.Perm (is.map (fun i => call w (request p i)) ++ calls w p pk s (compute w p))

theorem mem (e : Observation) : e ∈ trace w (program p pk) ↔
    (∃ i, call w (request p i) = e) ∨ e ∈ calls w p pk s (compute w p) := by
  rw [(HayateKeyLevels.setup w p pk s).mem_iff,List.mem_append,params,List.mem_ofFn]

theorem counted (h : Matches w p pk s is history) :
    history.length = is.length + HayateKeyPair.cost p := by
  rw [h.length_eq,List.length_append,List.length_map,HayateKeyLevels.length]

theorem profiles :
    HayateKeyPair.cost .b2_unitCol = 1056795 ∧
    HayateKeyPair.cost .b4_unitCol = 2113563 ∧
    HayateKeyPair.cost .b8_unitCol = 4227099 := by decide +kernel

theorem budget (n : ℕ) (h : Matches w p pk s is history) :
    max (history.length+n) (cost p+n) =
      max is.length 8 + HayateKeyPair.cost p + n := by
  rw [counted w p pk s is history h,cost]
  omega

variable (h : Matches w p pk s is history)
include h

theorem subset {e : Observation} (seen : e ∈ history) :
    e ∈ trace w (program p pk) := by
  rw [h.mem_iff,List.mem_append,List.mem_map] at seen
  rw [mem w p pk s]
  exact seen.imp_left fun ⟨i,_,he⟩ => ⟨i,he⟩

theorem fits {m : ℕ} (limit : 1830 ≤ m) :
    ∀ e ∈ history, permitted m e :=
  fun _ seen => HayatePreprocess.fits p pk w limit _ (subset w p pk s is history h seen)

theorem coverage (later : List Observation)
    (complete : ∀ i, i ∈ is ∨ call w (request p i) ∈ later)
    {e : Observation} (seen : e ∈ trace w (program p pk)) :
    e ∈ history ++ later := by
  rw [List.mem_append,h.mem_iff,List.mem_append,List.mem_map]
  rcases (mem w p pk s e).mp seen with (⟨i,rfl⟩|he)
  · exact (complete i).imp_left fun hi => Or.inl ⟨i,hi,rfl⟩
  exact Or.inl (Or.inr he)

theorem loaded (test : Test) (later : List Observation)
    (complete : ∀ i, i ∈ is ∨ call w (request p i) ∈ later)
    (log : ∀ e ∈ history ++ later, recorded w test e) :
    Loaded w (program p pk) test :=
  fun _ he => log _ (coverage w p pk s is history h later complete he)

theorem equivalent (test : Test) (later : List Observation)
    (complete : ∀ i, i ∈ is ∨ call w (request p i) ∈ later) :
    (∀ e ∈ history ++ later, recorded w test e) ↔
      Loaded w (program p pk) test ∧ ∀ e ∈ later, recorded w test e := by
  constructor
  · intro log
    exact ⟨loaded w p pk s is history h test later complete log,
      (List.forall_mem_append.mp log).2⟩
  rintro ⟨ok,rest⟩
  exact List.forall_mem_append.mpr
    ⟨fun _ he => ok _ (subset w p pk s is history h he),rest⟩

end
end FormalProof4FHE.HasteBoots.HayateSetupReplay
