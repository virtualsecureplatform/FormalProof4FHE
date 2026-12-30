module
public import FormalProof4FHE.HasteBoots.HayateSwitchLanePath

@[expose] public section
/-! The outer all iterator evaluates the extracted coordinate
predicate at each index until the first failure. A table captured on
a well-shaped call contains exactly the original values. -/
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

namespace Lanes
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}


variable {e : Encode p}

def run (q : Input p) (e : Encode p) (n : ℕ) := (List.range n).allM (q.test e)

theorem run_eq (q : Input p) (ok : law e q.enc) (bound : q.offset ≤ q.values.length)
    (size : n ≤ 6) :
    run q e n = some (checkColumns q.enc q.table q.ids (q.values.drop q.offset) n) := by
  have aux (ds : List ℕ) (bounded : ∀ i ∈ ds, i < 6) :
      ds.allM (q.test e) =
        some (ds.all fun i => if h : i < 6 then q.answer ⟨i,h⟩ else false) := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have hd := bounded d List.mem_cons_self
      have step : q.test e d = some (q.answer ⟨d,hd⟩) := test_eq q ⟨d,hd⟩ ok bound
      have tail := ih (fun i hi => bounded _ (List.mem_cons_of_mem d hi))
      rw [List.allM_cons,step,List.all_cons,dite_eq_left hd]
      cases q.answer ⟨d,hd⟩ <;> simp [tail]
  exact aux _ fun i hi => (List.mem_range.mp hi).trans_le size

def encode (p : Plan K) : Encode p := fun enc xs =>
  if xs.length = p.k then some (codeword enc (Rust.takeN p.k 0 xs)) else none

theorem encode_law (enc : Encoder p) : law (encode p) enc := by
  intro m
  simp only [encode,List.length_ofFn,take_ofFn,↓reduceIte]

def captured (enc : Encoder p) (ids : p.Draws) (table values : List K) (offset : ℕ) :
    Input p :=
  ⟨enc,Rust.takeN p.k 0 table,ids,values,offset⟩

theorem capture_table (enc : Encoder p) (ids : p.Draws) (table values : List K) (offset : ℕ)
    (len : table.length = p.k) :
    (captured enc ids table values offset).capture.field 0 = .custom (.value table) := by
  have eq : List.ofFn (Rust.takeN p.k 0 table) = table := by
    apply List.ext_getElem
    · simp [len]
    intro i _ lt
    simp [Rust.takeN,List.getElem?_eq_getElem lt]
  change Cell.custom (Data.value (p := p) (List.ofFn (Rust.takeN p.k 0 table))) = _
  rw [eq]

end Lanes

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
