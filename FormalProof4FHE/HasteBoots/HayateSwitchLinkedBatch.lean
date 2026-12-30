module
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawLayout

@[expose] public section
/-! Release execution of Claims::batch, including the state after the
coefficient request. A failed draw stops the program. The range and
scalar index operations consume the actual coefficient order. -/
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

variable {ids : (P a j).Draws}

def batchPrim (id : ℕ) (xs : List (Slot a)) : Option (Slot a) :=
  match id,xs with
  | 10,[.vector n _] => some (.word n)
  | 50,[.custom (.coeff l u β),.word 0] =>
    some (scalar (coeffArray (p := P a l) u β 0))
  | 135,[.custom (.coeff l u β),range] =>
    match range.field 0 with
    | .word 1 => some (.custom (.weights _ (coeffTail (p := P a l) u β)))
    | _ => none
  | 20,[x] => some x
  | 25,[v,w] => dotExt v w
  | _,_ => arithmetic id xs

abbrev DrawCoeffs (a : Setup) (j : Fin 6) (ids : (P a j).Draws) :=
  ℕ → Cursor → Option ((P a j).Coeff ids × Cursor)

def batchVM (j : Fin 6) (ids : (P a j).Draws) (draw : DrawCoeffs a j ids) :
    Machine (Atom a) Cursor :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 23,[.custom .tape,.word 5,.word n] =>
      (draw n m.state).map fun (β,u) => (.custom (.coeff j ids β),{ m with state := u })
    | _,_ => (batchPrim id xs).map (·,m)⟩

def batchArgs (v : K) (pts ix : Slot a) (xs : List K) : List (Slot a) :=
  [.data 0 (fun
    | 0 => scalar v
    | 1 => pts
    | 2 => ix
    | 3 => (vector xs).cell
    | _ => .empty),tape]

def batch (j : Fin 6) (ids : (P a j).Draws) (draw : DrawCoeffs a j ids)
    (v : K) (pts : Slot a) (xs : List K) (s : Cursor) : Write a :=
  (Code.eval (batchVM j ids draw) Code.batch 9
    (batchArgs v pts (.custom (.index j ids)) xs) s).map fun (y,t) => (y,tape,t)

theorem coefficient_fit (ids : (P a j).Draws) :
    (P a j).t + (picks ids).card ≤ 2^63 := by
  have small : ∀ i, (P a i).t + (P a i).count ≤ 2^63 := by
    simp only [P,plan]
    decide +kernel
  exact le_trans (Nat.add_le_add_left (picks_card ids) _) (small j)

attribute [local irreducible] Arithmetic.Coeff.source Arithmetic.checkedDot

theorem batch_eq (j : Fin 6) (ids : (P a j).Draws) (draw : DrawCoeffs a j ids)
    (v : K) (pts : Slot a) (xs : List K) (s : Cursor)
    (len : xs.length = (P a j).t + (picks ids).card) :
    batch j ids draw v pts xs s = (draw ((1 + xs.length) % 2^64) s).map fun (β,u) =>
      (Cell.pair (scalar (Model.weighted (p := P a j) ids β v xs))
        (.custom (.coeff j ids β)),tape,u) := by
  let vm := batchVM j ids draw
  let ys := batchArgs v pts (.custom (.index j ids)) xs
  let m := Code.before vm Code.batch 1 ys s
  have step : Code.invoke vm Code.batch 2 ys s =
      Code.resume 3 4 ((draw ((1 + xs.length) % 2^64) s).map fun (β,u) =>
        (.custom (.coeff j ids β),{m with state := u})) := by rfl
  unfold batch Code.eval
  rw [Code.invoke_add _ _ 2 7,step]
  cases draw ((1 + xs.length) % 2^64) s with
  | none => rfl
  | some r =>
    obtain ⟨β,u⟩ := r
    let vec := (vector (a := a) xs).cell
    let w := coeffTail (p := P a j) ids β
    let r := ({ m with state := u } : Locals _ _).write 3 (.custom (.coeff j ids β))
    let e : Code.Entry (Atom a) Cursor := ⟨4,[],u⟩
    let b := e.before vm Code.batch r.slots 4
    have call : vm.run Code.batch (.atBlock 4 r) 5 = Code.resume 14 12
        ((dotExt (.custom (.weights _ w)) vec).map (·,b)) := by rfl
    have count : (elements vec).length = (P a j).t + (picks ids).card := by
      rw [elements_vector]
      exact len
    rw [dotWeights_run w vec count (coefficient_fit ids)] at call
    let z := Arithmetic.Coeff.source.add
      (Arithmetic.Coeff.source.mul (coeffArray (p := P a j) ids β 0) v)
      (dot (coeffTail (p := P a j) ids β)
        (Rust.takeN ((P a j).t + (picks ids).card) 0 (elements (vector (a := a) xs).cell)))
    have ret : vm.run Code.batch (.atBlock 4
        (({ m with state := u } : Locals _ _).write 3 (.custom (.coeff j ids β)))) 7 =
        .returned (.pair (scalar z) (.custom (.coeff j ids β))) u := by
      rw [show 7 = 5+2 from rfl,Machine.run_add,call]
      refine congrArg (fun f => Progress.returned (Cell.data 0 f) u) ?_
      funext i
      match i with
      | 0 | 1 => rfl
      | _+2 => rfl
    unfold z at ret
    rw [Arithmetic.Coeff.source_eq,elements_vector] at ret
    simp only [Arithmetic.Coeff.spec] at ret
    rw [flatWeighted] at ret
    simp only [Option.map_some,Code.resume]
    erw [ret]
    rfl

def coeffDraw (c : Config a) (j : Fin 6) (ids : (P a j).Draws) : DrawCoeffs a j ids :=
  fun n s => (Sampling.draw c.api.hash c.feed s 5 n).map fun (vs,t) =>
    let size := (P a j).t + (picks ids).card + 1
    (coeffLayout (P a j).t (picks ids) (Rust.takeN size 0 vs),t)

theorem coeffDraw_eq (c : Config a) (j : Fin 6) (ids : (P a j).Draws) (s : Cursor)
    (n : ℕ) (len : n = (P a j).t + (picks ids).card + 1) :
    coeffDraw c j ids (n % 2^64) s = Transcript.query c.api.hash c.feed s 5 n
      ((channel liveRoots a j).coeff ids).read := by
  subst n
  let e := coeffLayout (P a j).t (picks ids)
  let size := (P a j).t + (picks ids).card + 1
  let t := s.feed c.api.hash [Wire.request 5 size]
  rw [Nat.mod_eq_of_lt (batch_size ids),coeffDraw,Sampling.draw_eq,Transcript.query_eq]
  change ((c.feed.get (PublicCoin.fields size) t.state).map
    fun vs => (List.ofFn vs,Sampling.logged size t)).map _ =
    (c.feed.get (fun r => (PublicCoin.fields size r).map e) t.state).map _
  rw [get_map,Option.map_map,Option.map_map]
  apply congrArg (Option.map · _)
  funext vs
  simp only [Function.comp_apply,take_ofFn]
  rfl

def batchDraw (c : Config a) (s : Cursor) (b : Slot a) : Write a :=
  match b.field 2 with
  | .custom (.index j ids) =>
    let xs := elements (b.field 3)
    if xs.length = (P a j).t + (picks ids).card then
      batch j ids (coeffDraw c j ids) (elem (b.field 0)) (b.field 1) xs s
    else none
  | _ => none

theorem batchDraw_eq (c : Config a) (s : Cursor) (b : Slot a) :
    batchDraw c s b = Model.batchDraw c s b := by
  unfold batchDraw Model.batchDraw
  split
  · rename_i _ j ids eq
    rw [eq]
    dsimp only
    split
    · rename_i len
      rw [batch_eq _ _ _ _ _ _ _ len,coeffDraw_eq _ _ _ _ _ (by omega),Transcript.query_eq,Option.map_map]
      rfl
    · rfl
  · split
    · rename_i _ bad _ j ids eq
      exact (bad j ids eq).elim
    · rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
