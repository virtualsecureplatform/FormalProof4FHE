module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashLeafCalls

@[expose] public section
/-! One visit to the mutable lane loop. Its buffer is cleared and
then receives the literal tag, index, width and packed column in order. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)
open Wire

namespace Hashing
variable {n d width : ℕ}


def pushAt (us : List Message) (i : ℕ) (tail : Message) : List Message :=
  us.set i (us[i]?.getD [] ++ tail)

def writeLane (us : List Message) (i : ℕ) (x : ColumnData) (w : ℕ) :=
  let a := us.set i []
  let b := pushAt a i tag
  let c := pushAt b i (littleEndian 8 x.1)
  let d := pushAt c i (littleEndian 8 w)
  pushAt d i (Serialize.bytes x.2)

theorem write_eq (us : List Message) (i : ℕ) (x : ColumnData)
    (good : i < us.length) : writeLane us i x x.2.length = us.set i (item x) := by
  simp only [writeLane,pushAt,List.set_set,List.getElem?_set_self good,
    Option.getD_some,List.nil_append]
  rfl

theorem one_lane (api : Backend) (s : State) (i : ℕ) (x : ColumnData) (xs : List ColumnData)
    (good : i < s.buf.length) (width : x.2.length = s.w) :
    LeafPath api (s.fill i (x::xs)) 10
      ({s with buf := s.buf.set i (item x)}.fill (i+1) xs) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
  change Cell.custom (Data.messages (writeLane s.buf i x s.w)) =
    Cell.custom (Data.messages (s.buf.set i (item x)))
  rw [← width,write_eq _ _ _ good]

theorem fill_done (api : Backend) (s : State) (i : ℕ) :
    LeafPath api (s.fill i []) 2 (s.frame 38) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
