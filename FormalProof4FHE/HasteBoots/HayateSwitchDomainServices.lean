module
public import FormalProof4FHE.HasteBoots.HayateSwitchDomainCheck

@[expose] public section
/-! Success-oriented models of checked integer conversion, vector operations and the two default constants. The domain root comes from the modeled Goldilocks cache. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Domains
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open Material (V Data ok)


def defaultFold : V :=
  (Code.evaluate (Code.plain (fun _ _ => none)) Code.foldDefault 1 []).getD .empty

def defaultFinal : V :=
  (Code.evaluate (Code.plain (fun _ _ => none)) Code.finalDefault 1 []).getD .empty

def globals : ℕ → V
  | 45 => defaultFold
  | 46 => defaultFinal
  | 49 => .word 6
  | _ => .empty

theorem values : globals 45 = .word 5 ∧ globals 46 = .word 4 := ⟨rfl,rfl⟩

def arithmetic : ℕ → List V → Option V
  | 101,[.word k] => some (.flag (decide (k = 2^k.log2)))
  | 102,[.word k] => if k = 0 then none else some (.word k.log2)
  | 143,[.word k] => if k < 2^32 then some (ok (.word k)) else none
  | 144,[.data 0 f,_] | 153,[.data 0 f,_] => some (ok (f 0))
  | 145,[.data 0 f] | 149,[.data 0 f] | 154,[.data 0 f] => some (ok (f 0))
  | 146,[.word a,.word n] =>
    if n < 64 then some (.present (.word ((a <<< n) % 2^64))) else none
  | 148,[.data 1 f,_] | 156,[.data 1 f,_] => some (ok (f 0))
  | 150,[.word a,.word b] =>
    if a*b < 2^64 then some (.present (.word (a*b))) else none
  | 151,[.word a,.word b] | 160,[.word a,.word b] => some (.word (max a b))
  | 32,[.word a,.word b] => some (.word (min a b))
  | 161,[.word a,.word b] => if b = 0 then none else some (.word ((a+b-1)/b))
  | 162,[.word a,.word b] => some (.word (a-b))
  | _,_ => none

def fetch (d : ℕ) := (lookupRoot {} d).map (fun x => ok (Material.base x))

def check (x : Goldilocks) (n : ℕ) (op test : V) :=
  (checked x n op test).map fun z => Cell.present (Material.base z)

abbrev Lookup := ℕ → Option V
abbrev Checked := Goldilocks → ℕ → V → V → Option V

def scheduleVM (table : Lookup) (verify : Checked) : Machine Data Unit :=
  ⟨globals,fun id args m =>
    match id,args with
    | 152,[.word d] => (table d).map (·,m)
    | 155,[.custom (.base u),.word d,op,test] => (verify u d op test).map (·,m)
    | 157,[] => some (.custom (.counts []),m)
    | 158,[.custom (.counts ns)] => some (.flag ns.isEmpty,m)
    | 159,[.ptr p,.word n] => do
      let .custom (.counts ns) := m.slots p | none
      some (.absent,m.write p (.custom (.counts (ns ++ [n]))))
    | _,_ => (arithmetic id args).map (·,m)⟩


def Cached (table : Lookup) := ∀ i, table (bits i) = some (ok (Material.base (candidate i)))
def Verified (verify : Checked) := ∀ i op test,
  verify (candidate i) (bits i) op test = some (.present (Material.base (liveRoots i)))

theorem fetched : Cached fetch := by
  intro i
  rw [fetch,lookup_eq i _ ConcreteNTTGoldCache.empty_valid]
  rfl

theorem verified : Verified check := by
  intro i op test
  rw [check,checked_eq]
  rfl

end Domains

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
