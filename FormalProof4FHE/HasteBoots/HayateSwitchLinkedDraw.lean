module
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawPoints
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedTape

@[expose] public section
/-! The two public configurations select raw field sampling for
the row vector and the sumcheck scalar. The zero-coordinate case
binds its request without consuming any oracle bytes. -/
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


structure FlatChannels (c : Config a) : Prop where
  initial : c.head.read = PublicCoin.fields (P a c.top).d
  single : c.coin.read = fun r => (PublicCoin.fields 1 r).map PublicCoin.single

theorem channels (a : Setup) (api : Backend) (f : Feed) (role : Bool) :
    FlatChannels (config a api f role) := by
  have flat (n : ℕ) (r : Response) :
      (PublicCoin.fields n r).map (Equiv.refl _) = PublicCoin.fields n r := by
    cases PublicCoin.fields n r <;> rfl
  cases role <;> constructor
  · exact funext (flat (P a 0).d)
  · rfl
  · exact funext (flat (P a 2).d)
  · rfl

def fieldDraw (c : Config a) (s : Cursor) (tag n : ℕ) : Write a :=
  (Sampling.draw c.api.hash c.feed s tag n).map fun (vs,t) => ((vector vs).cell,tape,t)

theorem head_eq (c : Config a) (s : Cursor) (n : ℕ)
    (head : Sampler Response (Fin n → K)) (eq : head.read = PublicCoin.fields n) :
    fieldDraw c s 7 n = Model.drawHead c s n head := by
  rw [fieldDraw,Sampling.draw_eq,Option.map_map]
  cases n with
  | zero =>
    let t := s.feed c.api.hash [Wire.request 7 0]
    have empty : c.feed.get (PublicCoin.fields 0) t.state = some Fin.elim0 := by
      apply Feed.early
      change some _ = some _
      exact congrArg some (Subsingleton.elim _ _)
    erw [empty]
    rfl
  | succ n =>
    rw [Model.drawHead,offer,eq]
    rfl

theorem scalar_eq (c : Config a) (s : Cursor) (ok : FlatChannels c) :
    fieldDraw c s 11 1 = Model.scalarDraw c s := by
  rw [fieldDraw,Sampling.draw_eq,Option.map_map,Model.scalarDraw,offer,ok.single,
    get_map,Option.map_map]
  apply congrArg (Option.map · _)
  funext v
  simp only [Function.comp_apply,List.ofFn_succ,List.ofFn_zero]
  rfl

def drawWrite (c : Config a) (id : ℕ) (v : Slot a) (xs : List (Slot a))
    (s : Cursor) : Write a :=
  match id,v,xs with
  | 17,.custom .tape,[layer] => (stageKey layer).bind fun i => pointDraw c i s
  | 23,.custom .tape,[.word 7,.word n] =>
    if n = (P a c.top).d then fieldDraw c s 7 n else none
  | 23,.custom .tape,[.word 11,.word 1] => fieldDraw c s 11 1
  | _,_,_ => tapeWrite c id v xs s

theorem drawWrite_eq (c : Config a) (ok : FlatChannels c) : drawWrite c = Model.write c := by
  funext id v xs s
  unfold drawWrite
  rw [tapeWrite_eq]
  split
  · simp_rw [pointDraw_eq]
    rfl
  · rename_i n
    change (if n = (P a c.top).d then _ else none) =
      (if n = (P a c.top).d then Model.drawHead c s (P a c.top).d c.head else none)
    split
    · subst n
      exact head_eq c s _ _ ok.initial
    · rfl
  · exact scalar_eq c s ok
  · rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
