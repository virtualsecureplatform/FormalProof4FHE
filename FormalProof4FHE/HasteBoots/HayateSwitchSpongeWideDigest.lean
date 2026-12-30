module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideRows

@[expose] public section
/-! The per-lane invariant is the digest of the remaining suffix
starting from the current state. One full block preserves it and
the final padding routine computes it. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Wide

variable (k : Kernel W) (s : State W) (xs : Vector Bytes) {n o : ℕ}

def entries (xs : Vector Bytes) : Grid W := fun i => values (xs (Fin.ofNat 8 i))

theorem entries_eq (i : Fin 8) : entries (W := W) xs i.val = values (xs i) := by
  unfold entries
  rw [show Fin.ofNat 8 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

def target (k : Kernel W) (s : State W) (xs : Vector Bytes) (o : ℕ) : Vector Digest :=
  fun i => k.finish (lane s i) ((xs i).drop o)

theorem directWord (h : o+136 ≤ n) (fit : n < 2^64) (i : Fin 8) (w : ℕ) (hw : w < 17) :
    chunk (entries (W := W) xs i.val) ((Block.direct n o h fit).pos w) =
      pageWord (((xs i).drop o).take 136) w := by
  funext j
  simp only [entries_eq,chunk,bits,window,Block.pos,Block.offset,values,byte_octet,
    pageWord,List.getElem?_take,ite_eq_left (by omega : w*8+j.val < 136),List.getElem?_drop,
    Nat.add_assoc]

theorem direct_eq (size : ∀ i, (xs i).length = n) (h : o+136 ≤ n) (fit : n < 2^64) :
    target k (advanceState k (.direct n o h fit) (entries xs) s) xs (o+136) =
      target k s xs o := by
  funext i
  have full : ¬ ((xs i).drop o).length < 136 := by rw [List.length_drop,size]; omega
  unfold target
  conv => rhs; rw [Kernel.finish,ite_eq_right full,List.drop_drop]
  rw [lane_eq k _ _ _ i _ (directWord xs h fit i)]

theorem suffix_eq (t : Tail W) (inGrid : t.src = entries xs) (size : ∀ i, (xs i).length = t.n) :
    k.output (advanceState k .padded (rows t 8) s) = target k s xs t.o := by
  funext i
  have n : ((xs i).drop t.o).length = t.len := by rw [List.length_drop,size,Tail.len]
  have v : Fits (rest t i.val) ((xs i).drop t.o) := by
    intro j _
    simp only [rest,window,inGrid,entries_eq,values,byte_octet,List.getElem?_drop]
  rw [target,Kernel.finish,ite_eq_left (n.trans_lt t.bound),output_lane,
    lane_eq k _ _ _ i _ (paddedWord t i n v)]

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
