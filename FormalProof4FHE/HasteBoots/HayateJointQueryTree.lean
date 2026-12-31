module
public import FormalProof4FHE.HasteBoots.HayateJointQueryBytes
public import FormalProof4FHE.HasteBoots.HayateSwitchHonestAgain

@[expose] public section
/-! The tree built by the verifier has exactly the logged inputs of the public key tree, including internal nodes in top-down order. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Verifier (P)
open HayateWide (Reads)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor}
    {m n : ℕ} {api alt : Backend} {f : Feed} {rest : SetupTail}
    {keys : List Bytes} {A Y : Type} {w : A → Y} {I : Access A Y}

namespace PublicRows
variable {H G : Hash} {b : ℕ} {pk : HayateStatementWords.Key}
open Honest (tree input)

theorem input_again {width d : ℕ} {cols : ℕ → Column width}
    (same : EqualOn H G (Honest.tree H cols d)) (j h : ℕ) (pos : j < 2^h) :
    input G cols (d-h) j = input H cols (d-h) j := by
  cases e : d-h with
  | zero => rfl
  | succ k =>
    rw [input,input,Honest.node_again same k (h+1) (2*j) (by omega)
      (by rw [pow_succ];omega),Honest.node_again same k (h+1) (2*j+1) (by omega)
      (by rw [pow_succ];omega)]

theorem tree_again {width d : ℕ} {cols : ℕ → Column width}
    (same : EqualOn H G (Honest.tree H cols d)) :
    Honest.tree G cols d = Honest.tree H cols d := by
  unfold Honest.tree
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro h _
  apply List.map_congr_left
  exact fun j mem => input_again same j h (List.mem_range.mp mem)

def readTree (I : Access A Y) (a : Setup) (u : Matrix i n) :=
  Honest.build (columns a u) I (stage i).N.log2 1

theorem readTree_ok (I : Access A Y) (w : A → Y) (a : Setup) (u : Matrix i n) :
    (readTree I a u).result w = ([commit a (I.hash w) u],calls a (I.hash w) u) ∧
    (readTree I a u).cost w ≤ (calls a (I.hash w) u).length := by
  have h := Honest.build_ok (columns a u) I w (stage i).N.log2 1
  rw [Honest.single] at h
  exact h

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
