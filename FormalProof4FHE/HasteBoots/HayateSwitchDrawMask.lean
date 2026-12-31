module
public import FormalProof4FHE.HasteBoots.HayateSwitchDrawFrame
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedChunk

@[expose] public section
/-! The index callback masks a little-endian word. It does not apply
the scalar rejection predicate. The slice bound is a consequence of
the stage's public number of draws. -/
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

namespace Sampling
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)
open HayateTape (Word)
open NativeAtomicIndexLaw (blocks)
open CanonicalByteMask (decode)
variable {m n : ℕ}


open NativeIndexRequest (typedDraws)

inductive IndexData where
  | tape
  | key (k : Bytes)
  | limited (k : Bytes) (n : ℕ)
  | list (original current : List ℕ)

abbrev IX := Cell IndexData

def layer (domain count : ℕ) : IX :=
  .data 0 fun
    | 0 => .pair .empty (.word domain)
    | 3 => .word count
    | _ => .empty

def mask (stage : IX) (w : Word) : Option ℕ := do
  let (x,_) ← word [w]
  let .word u ← Code.evaluate (Code.plain fun _ _ => none) Code.maskIndex 1
    [.pair stage .empty,.pair (.word x) .empty] | none
  return u

theorem mask_eq {b domain : ℕ} (eq : domain = 2^b) (le : b ≤ 64)
    (count : ℕ) (w : Word) :
    mask (layer domain count) w = some (CanonicalByteMask.low b w).val := by
  subst domain
  rw [mask,word_eq,CanonicalByteMask.low_val]
  change some (decode w &&& ((2^b + 2^64 - 1) % 2^64)) = some (decode w &&& (2^b-1))
  have pos : 0 < 2^b := by positivity
  have cap := Nat.pow_le_pow_right (by decide : 1 ≤ 2) le
  rw [show 2^b + 2^64 - 1 = 2^b-1+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

def masked (st : IX) (count : ℕ) (r : Response) :=
  ((List.ofFn (blocks responseWords r)).take count).mapM (mask st)

theorem take_blocks (cnt : n ≤ m) (r : Fin (m*8) → Byte) :
    (List.ofFn (blocks m r)).take n =
      List.ofFn (blocks n (HayateQuantumFold.firstBytes cnt r)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left cnt]
  intro i _ _
  rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
  rfl

theorem low_block (b : ℕ) (r : Fin (n*8) → Byte) (i : Fin n) :
    CanonicalByteMask.low b (blocks n r i) = typedDraws b n r i := by
  unfold typedDraws
  apply congrArg _
  funext j
  apply congrArg r
  exact Fin.ext (by simp [finProdFinEquiv,Nat.add_comm])

theorem masked_eq {b domain : ℕ} (eq : domain = 2^b) (le : b ≤ 64)
    (cnt : n ≤ responseWords) (r : Response) :
    masked (layer domain n) n r =
      some ((List.ofFn (typedDraws b n (HayateQuantumFold.firstBytes cnt r))).map Fin.val) := by
  unfold masked
  rw [take_blocks cnt]
  let v := blocks n (HayateQuantumFold.firstBytes cnt r)
  have agree : mask (layer domain n) = fun w => some (CanonicalByteMask.low b w).val :=
    funext (mask_eq eq le n)
  rw [agree]
  have pureMap := List.mapM_pure (m := Option) (l := List.ofFn v)
    (f := fun w => (CanonicalByteMask.low b w).val)
  erw [show (List.ofFn v).mapM (fun w => some (CanonicalByteMask.low b w).val) =
          some ((List.ofFn v).map fun w => (CanonicalByteMask.low b w).val) from pureMap]
  simp only [v,List.map_ofFn,Function.comp_def,low_block]

end Sampling

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
