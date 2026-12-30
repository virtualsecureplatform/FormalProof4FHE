module
public import FormalProof4FHE.HasteBoots.HayateSwitchLaneCall

@[expose] public section
/-! The checked encoder receives exactly the table's indicated
coordinate in message order. The final zip is over the opened indices
and the actual suffix after all point claims. -/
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

def Input.start (q : Input p) (d : Fin 6) : Code.Entry (Data p) Unit :=
  ⟨0,[(1,q.capture),(2,.pair (.word d) .empty)],()⟩

def Input.mapped (q : Input p) (d : Fin 6) :=
  q.frame d 6 [(5,.custom (.coords (List.ofFn (q.coords d))))]

def Input.code (q : Input p) (d : Fin 6) := codeword q.enc (q.coords d)

def Input.encoded (q : Input p) (d : Fin 6) :=
  q.frame d 13 [(12,.custom (.code (q.code d)))]

def Input.zipped (q : Input p) (d : Fin 6) :=
  q.frame d 19 [(12,.custom (.code (q.code d))),(20,.custom (.indices q.indices)),
    (25,.custom (.value (q.values.drop q.offset)))]

theorem collect_path (e : Encode p) (q : Input p) (d : Fin 6) :
    Path e (q.start d) 3 (q.mapped d) := by
  intro b
  let m := (q.start d).before (vm e) Code.checkLane b 2
  change Code.Entry.has _ (Code.resume 5 6 (show Option (V p × Locals (Data p) Unit) from do
    let ys ← (List.ofFn q.table).mapM (project p d)
    return (.custom (.coords ys),m)))
  rw [coords_eq,List.map_ofFn]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem encode_path (q : Input p) (d : Fin 6) (ok : law e q.enc) :
    Path e (q.mapped d) 3 (q.encoded d) := by
  intro b
  let m := (q.mapped d).before (vm e) Code.checkLane b 2
  change Code.Entry.has _ (Code.resume 12 13
    ((e q.enc (List.ofFn (q.coords d))).map fun f => (.custom (Data.code f),m)))
  rw [ok]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem zip_path (e : Encode p) (q : Input p) (d : Fin 6) (le : q.offset ≤ q.values.length) :
    Path e (q.encoded d) 4 (q.zipped d) := by
  intro b
  let m := (q.encoded d).before (vm e) Code.checkLane b 3
  change Code.Entry.has _ (Code.resume 25 19
    ((if q.offset ≤ q.values.length then some (Cell.custom (Data.value (p := p)
        (q.values.drop q.offset))) else none).map (·,m)))
  rw [ite_eq_left le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def Input.answer (q : Input p) (d : Fin 6) :=
  checkLane q.enc q.table q.ids (q.values.drop q.offset) d

theorem compare_path (e : Encode p) (q : Input p) (d : Fin 6) :
    Path e (q.zipped d) 2 (q.frame d 21 [(0,.flag (q.answer d))]) := by
  intro b
  let m := (q.zipped d).before (vm e) Code.checkLane b 1
  change Code.Entry.has _ (Code.resume 0 21 (show Option (V p × Locals (Data p) Unit) from do
    let pass ← (q.indices.zip (q.values.drop q.offset)).allM (equal (q.code d) d)
    return (.flag pass,m)))
  rw [all_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem test_eq (q : Input p) (d : Fin 6) (ok : law e q.enc) (le : q.offset ≤ q.values.length) :
    q.test e d = some (q.answer d) := by
  have path := (((collect_path e q d).trans (encode_path q d ok)).trans
    (zip_path e q d le)).trans (compare_path e q d)
  have out : Code.Total (vm e) Code.checkLane (q.frame d 21 [(0,.flag (q.answer d))]) 3
      (fun v _ => v = .flag (q.answer d)) :=
    Code.Total.returned (v := .flag (q.answer d)) (s := ()) (fun _ => rfl) rfl
  have endPath := out.after path (m := 15) (by decide)
  obtain ⟨v,s,run,eq⟩ := endPath.use (o := .atBlock 0 (Code.args (q.args d) ()))
    ⟨rfl,rfl,rfl,rfl,trivial⟩
  unfold Input.test Code.evaluate Code.eval Code.invoke
  rw [run,eq]
  rfl

end Lanes

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
