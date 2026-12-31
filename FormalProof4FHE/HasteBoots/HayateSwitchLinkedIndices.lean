module
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawIndices
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedDraw

@[expose] public section
/-! Restore the with-replacement indices as proof data only after
checking the actual returned vector against their ordered distinct
positions. Every public stage fits the first XOF buffer. -/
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


def indexed (j : Fin 6) (raw out : List ℕ) : Option (Slot a) :=
  let p := P a j
  let ids : p.Draws := fun l =>
    ⟨Rust.takeN p.count 0 raw l % p.n,Nat.mod_lt _ p.pos⟩
  if out = Wire.positions ids then some (.custom (.index j ids)) else none

theorem indexed_eq (ids : (P a j).Draws) :
    indexed (a := a) j ((List.ofFn ids).map Fin.val) (Wire.positions ids) =
      some (.custom (.index j ids)) := by
  unfold indexed
  dsimp only
  simp only [List.map_ofFn,take_ofFn]
  have exactIds : (fun l => (⟨(ids l).val % (P a j).n,
        Nat.mod_lt _ (P a j).pos⟩ : Fin (P a j).n)) = ids :=
    funext fun l => Fin.ext (Nat.mod_eq_of_lt (ids l).isLt)
  simp only [Function.comp_apply,exactIds,↓reduceIte]

theorem index_spec (H : Hash) (f : Feed) (s : Cursor) {b domain : ℕ}
    (eq : domain = 2^b) (le : b ≤ 64) (cnt : n ≤ responseWords) (pos : 0 < n) :
    let t := s.feed H [Wire.request 4 n]
    ∃ ids, f.get (drawSampler n domain b cnt eq le).read t.state = some ids ∧
      Sampling.indices H f s domain n =
        some ((List.ofFn ids).map Fin.val,Wire.positions ids,t.ask) := by
  subst domain
  let t := s.feed H [Wire.request 4 n]
  refine ⟨_,Feed.early f (drawSampler_val _ _ _ _ _ _ _),?_⟩
  exact Sampling.indices_eq H f s rfl le cnt pos

def indexDraw (c : Config a) (j : Fin 6) (s : Cursor) : Write a :=
  (Sampling.indices c.api.hash c.feed s (P a j).n (P a j).count).bind fun (raw,out,t) =>
    (indexed j raw out).map (·,tape,t)

theorem indexDraw_eq (c : Config a) (j : Fin 6) (s : Cursor) :
    indexDraw c j s = Model.indexDraw c j s := by
  have positive : ∀ i, 0 < (P a i).count := by simp only [P,plan]; decide +kernel
  have bound : halfBits j + 1 ≤ 64 := by have := (powers j).2; omega
  obtain ⟨ids,hit,found⟩ := index_spec c.api.hash c.feed s
    (powers j).1 bound (PublicCoin.room j).1 (positive j)
  rw [indexDraw,Model.indexDraw,offer]
  erw [found,hit]
  simp only [Option.bind_some]
  erw [indexed_eq (a := a) (j := j) ids]
  rfl

def challengeWrite (c : Config a) (id : ℕ) (v : Slot a) (xs : List (Slot a))
    (s : Cursor) : Write a :=
  match id,v,xs with
  | 32,.custom .tape,[layer] => (stageKey layer).bind fun i => indexDraw c i s
  | _,_,_ => drawWrite c id v xs s

theorem challengeWrite_eq (c : Config a) (ok : FlatChannels c) :
    challengeWrite c = Model.write c := by
  funext id v xs s
  unfold challengeWrite
  rw [drawWrite_eq _ ok]
  split
  · simp_rw [indexDraw_eq]
    rfl
  · rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
