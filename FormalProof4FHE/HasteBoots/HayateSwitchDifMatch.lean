module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifCell

@[expose] public section
/-! Follow the extracted WHIR matching-plan guard. On the live
chain every table lookup succeeds and the equality callback accepts.
At length 32, the guard stops the serial loop before the lookup. -/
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
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


abbrev Lookup := V → ℕ → Option V

def localLookup (cap : V) (d : ℕ) := query loadTable cap (ok (.word d))

def matchingBody := resolve Code.matchingPlan

def usingPlan (op : Ops) (get : Lookup) : Machine Data Unit :=
  ⟨globals,fun id args m =>
    match id,args with
    | 548,[.word n] => some (.word (if n = 0 then 64 else 63 - n.log2),m)
    | 542,[cap,x] => do
      let .word l := x.field 0 | none
      (get cap l).map (·,m)
    | 545,[cap,xs] => (Code.evaluate (Code.plain op) Code.planEqual 2 [cap,xs]).map (·,m)
    | _,_ => none⟩

abbrev planVM := usingPlan fields

def planArgs (n : ℕ) (w : F) : List V := [.word n,base w,.absent,.absent]

def matching (get : Lookup) (n : ℕ) (w : F) : Option V := do
  let v ← Code.evaluate (usingPlan sourceFields get) matchingBody 11 (planArgs n w)
  match v with
  | .data 1 f => some (.present (f 0))
  | .data 0 _ => some .absent
  | _ => none

def cacheVM (get : Lookup) := Code.plain (X := Data) fun
  | 522,[.word n,.custom (.base w),.data 0 _,.data 0 _] => matching get n w
  | _,_ => none

def cached (n : ℕ) (w : F) :=
  Code.evaluate (cacheVM localLookup) Code.cachedPlan 2 [.word n,base w]

theorem cached_eq (n : ℕ) (w : F) :
    cached n w = matching localLookup n w := by
  let m := Code.before (cacheVM localLookup) Code.cachedPlan 0 [.word n,base w] ()
  have first : Code.invoke (cacheVM localLookup) Code.cachedPlan 1 [.word n,base w] () =
      Code.resume 0 2 ((matching localLookup n w).map (·,m)) := rfl
  rw [cached,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,first]
  cases matching localLookup n w <;> rfl

theorem stop (w : F) : cached 32 w = some .absent := by
  rw [cached_eq,matching,sourceFields_eq]
  rfl

def wanted (d : ℕ) (w : F) :=
  Cell.present (.pair (table d w) (base w))

def resumed (d : ℕ) (w : F) : Frame Unit :=
  ⟨12,[(2,base w),(4,.absent),(15,wanted d w)],()⟩

theorem reached (get : Lookup) (lo : 5 ≤ d) (hi : d ≤ 19) (w : F)
    (h : get .absent d = some (wanted d w)) :
    (resumed d w).has (Code.invoke (planVM get) matchingBody 4 (planArgs (2^(d+1)) w) ()) := by
  let xs := planArgs (2^(d+1)) w
  let m := Code.before (planVM get) matchingBody 3 xs ()
  have start : Code.invoke (planVM get) matchingBody 4 xs () =
      Code.resume 15 12 ((get .absent d).map (·,m)) := by
    unfold m xs
    interval_cases d <;> rfl
  change Code.Entry.has _ (Code.invoke (planVM get) matchingBody 4 xs ())
  rw [start,h]
  unfold m xs
  interval_cases d <;> exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem matched (get : Lookup) (lo : 5 ≤ d) (hi : d ≤ 19) (w : F)
    (h : get .absent d = some (wanted d w)) :
    matching get (2^(d+1)) w = some (.present (table d w)) := by
  obtain ⟨b,r⟩ := Code.Entry.restart (reached get lo hi w h)
  rw [matching,sourceFields_eq,Code.evaluate,Code.eval,Code.invoke_add _ _ 4 7,r]
  let m := (resumed d w).before (planVM get) matchingBody b 2
  have found : (planVM get).run matchingBody ((resumed d w).start b) 3 =
      Code.resume 21 18 (some (.flag (decide (w = w)),m)) := rfl
  rw [show (7 : ℕ) = 3+4 from rfl,Machine.run_add,found,show decide (w = w) = true by simp]
  rfl

theorem cache_hit (lo : 5 ≤ d) (hi : d ≤ 19) :
    cached (2^(d+1)) (generator (d+1)) = some (.present (table d (generator (d+1)))) := by
  rw [cached_eq]
  exact matched _ lo hi _ (query_live (by omega) hi _)

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
