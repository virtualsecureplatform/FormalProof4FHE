module
public import FormalProof4FHE.HasteBoots.HayateSwitchReadReceipt
public import FormalProof4FHE.HasteBoots.HayateSwitchHonestSound

@[expose] public section
/-! Build a whole level at a time. A forest with n roots and
depth d+1 consists of a row of n parents above 2n roots of depth d.
This accounts for all preimages, including those never opened. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

open HayateGoldSix NativeFields Plan

variable {b : Registry} {H : Hash} {names : Names} {f : Feed} {style : Metadata}
    {s : Cursor} {d : ℕ} {p q : Plan K}
namespace Honest



open HayateWide (Reads)
open WhirMultiProof (node)
variable {A Y : Type} {width : ℕ} (cols : ℕ → Column width)

def row (H : Hash) (d n : ℕ) := (List.range n).map (input H cols d)

def forest (H : Hash) (d n : ℕ) :=
  (List.range (d+1)).flatMap fun h => row cols H (d-h) (2^h * n)

theorem single (H : Hash) (d : ℕ) : forest cols H d 1 = tree H cols d := by
  simp only [forest,row,tree,Nat.mul_one]

theorem base_row (H : Hash) (n : ℕ) : forest cols H 0 n = row cols H 0 n := by
  simp [forest,List.range_succ_eq_map]

theorem expand (H : Hash) (d n : ℕ) :
    forest cols H (d+1) n = row cols H (d+1) n ++ forest cols H d (2*n) := by
  unfold forest
  rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  simp only [Nat.sub_zero,pow_zero,one_mul,Nat.succ_sub_succ_eq_sub,
    pow_succ,Nat.mul_assoc]

def up (l n : ℕ) (ds : List Digest) :=
  (List.range n).map fun j =>
    node l j (ds[2*j]?.getD 0,ds[2*j+1]?.getD 0)

theorem up_eq (H : Hash) (d n : ℕ) :
    up (d+1) n ((row cols H d (2*n)).map H) = row cols H (d+1) n := by
  unfold up row
  apply List.map_congr_left
  intro j hj
  have le := List.mem_range.mp hj
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_map,List.getElem?_map,
    List.getElem?_range (by omega),List.getElem?_range (by omega)]
  rfl

variable (I : Access A Y)

def level (ks tail : List Bytes) : Reads A Y (List Digest × List Bytes) :=
  (I.many ks).bind fun hs => .done (hs,ks ++ tail)

def build : ℕ → ℕ → Reads A Y (List Digest × List Bytes)
  | 0,n => level I ((List.range n).map fun j => leaf j (cols j)) []
  | d+1,n =>
    (build d (2*n)).bind fun child => level I (up (d+1) n child.1) child.2

theorem build_ok (w : A → Y) (d n : ℕ) :
    (build cols I d n).result w =
      ((row cols (I.hash w) d n).map (I.hash w),forest cols (I.hash w) d n) ∧
    (build cols I d n).cost w ≤ (forest cols (I.hash w) d n).length := by
  induction d generalizing n with
  | zero =>
    simp only [base_row,build,level,Reads.result_bind,Reads.cost_bind,Access.digests,
      Reads.result,Reads.cost,List.append_nil,Nat.add_zero]
    exact ⟨rfl,I.many_cost _ _⟩
  | succ d ih =>
    obtain ⟨eq,cost⟩ := ih (2*n)
    simp only [expand,build,level,Reads.result_bind,Reads.cost_bind,eq,up_eq,Access.digests,
      Reads.result,Reads.cost,Nat.add_zero,List.length_append]
    exact ⟨trivial,(Nat.add_comm _ _).le.trans (Nat.add_le_add (I.many_cost _ _) cost)⟩

end Honest

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
