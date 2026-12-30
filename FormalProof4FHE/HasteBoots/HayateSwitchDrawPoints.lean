module
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawLayout

@[expose] public section
/-! Execute the release point request, dimension multiplication,
chunking and to_vec iterator at a public stage. Positivity and the
machine word bound follow from the six concrete plans. -/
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

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model


abbrev FieldDraw := Cursor → ℕ → ℕ → Option (List K × Cursor)

def pointVM (draw : FieldDraw) : Machine (Atom a) Cursor :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 22,[.word k] => some (.word k.log2,m)
    | 23,[.custom .tape,.word tag,.word n] =>
      (draw m.state tag n).map fun (vs,t) => ((vector vs).cell,{m with state := t})
    | 20,[x] => some (x,m)
    | 58,[x,.word n] => some (.pair x (.word n),m)
    | 59,[chunks,.fn 57] =>
      match chunks.field 1 with
      | .word n => some (copyChunks n (elements (chunks.field 0)),m)
      | _ => none
    | 60,[x] => some (x,m)
    | _,_ => none⟩

def pointRun (draw : FieldDraw) (j : Fin 6) (s : Cursor) : Write a :=
  (Code.eval (pointVM draw) Code.points 8 [tape,(stageAt a j).cell] s).map
    fun (v,t) => (v,tape,t)

theorem pointRun_eq (draw : FieldDraw) (j : Fin 6) (s : Cursor) :
    pointRun (a := a) draw j s =
      (draw s 3 ((P a j).t * (P a j).m)).map fun (vs,t) =>
        (copyChunks (P a j).m vs,tape,t) := by
  let vm := pointVM (a := a) draw
  let xs : List (Slot a) := [tape,(stageAt a j).cell]
  let m := Code.before vm Code.points 1 xs s
  have step : Code.invoke vm Code.points 2 xs s =
      Code.resume 11 4 ((draw s 3 (((P a j).m * (P a j).t) % 2^64)).map
        fun (vs,t) => ((vector vs).cell,{m with state := t})) := by rfl
  rw [Nat.mod_eq_of_lt (point_size a j).2.2,Nat.mul_comm] at step
  unfold pointRun Code.eval
  rw [Code.invoke_add _ _ 2 6]
  erw [step]
  cases draw s 3 ((P a j).t * (P a j).m) with
  | none => rfl
  | some r =>
    obtain ⟨vs,t⟩ := r
    change some (copyChunks (a := a) (P a j).m (elements (vector (a := a) vs).cell),tape,t) = _
    rw [elements_vector]
    rfl

def pointDraw (c : Config a) (j : Fin 6) (s : Cursor) : Write a :=
  pointRun (Sampling.draw c.api.hash c.feed) j s

theorem pointDraw_eq (c : Config a) (j : Fin 6) (s : Cursor) :
    pointDraw c j s = Model.pointDraw c j s := by
  let p := P a j
  let t := s.feed c.api.hash [Wire.request 3 (p.t * p.m)]
  have pos : p.t * p.m ≠ 0 := by
    rw [Nat.mul_comm]
    exact (point_size a j).2.1.ne'
  rw [pointDraw,pointRun_eq,Sampling.draw_eq,Model.pointDraw,offer,Nat.mul_comm p.m p.t]
  change ((c.feed.get (PublicCoin.fields (p.t * p.m)) t.state).map
    fun vs => (List.ofFn vs,Sampling.logged (p.t*p.m) t)).map _ =
    (c.feed.get (fun r => (PublicCoin.fields (p.t*p.m) r).map (pointLayout p.t p.m))
      t.state).map _
  rw [get_map,Option.map_map,Option.map_map]
  apply congrArg (Option.map · _)
  funext vs
  simp only [Function.comp_apply,Sampling.logged,ite_eq_right pos,copyChunks_eq (a := a) (j := j)]
  rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
