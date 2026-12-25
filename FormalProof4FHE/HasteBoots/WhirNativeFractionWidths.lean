module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSchedule
public import FormalProof4FHE.HasteBoots.WhirHonestNativeJob
public import FormalProof4FHE.HasteBoots.WhirHonestTerminalWriter
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionWidths
open InputIndexedOracle (Input World bytes)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirHonestNativeReplies (bytesOf)
noncomputable section
open WhirNativeFractionMeter (Log start starts input absorbed rate blocks answers Allowed Valid Traffic)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots)
open WhirLookupTop (Top)
open WhirGateWire (ordinal four scalar)
open WhirGkrTerminal (Data)
open WhirHonestNativeJob (terminal)
open WhirHonestTerminalWriter (send suffix)
open WhirGkrLayout (Chain)
open WhirHonestPointers (Plan)
open WhirOtp (Memory)
open WhirNativeFractionSchedule (schedule last bytesIn)
open WhirNativeFractionTraffic (fee)

def top (k : ℕ) := 44 + 4*(ordinal k).length + 231*k
def tail (k : ℕ) := 51 + (ordinal k).length + k*33

theorem topWidth {n : ℕ} (x : Top n) : (WhirLookupTop.frame x).length = top n := by
  simp only [WhirLookupTop.frame,TranscriptFrame.encode_length,WhirLookupTop.header,
    WhirLookupTop.tail,List.length_append,WhirMultiProof.array_len four WhirGateWire.four_size,
    WhirMultiProof.array_len scalar WhirGateWire.scalar_size,top,
    show WhirLookupTop.tag.length = 27 by decide +kernel]
  omega

theorem tailWidth {s : Setup} {n m r : ℕ} (c : Chain s n m)
    (a : Memory) (p : Plan s r) (d : Data s) (width : d.shape.extra = 0) :
    (suffix a p d (terminal d) c).length = tail d.bank.size := by
  simp only [suffix,send,TranscriptFrame.encode_length,WhirTerminalWire.payload,
    List.length_append,WhirMultiProof.array_len WhirTerminalWire.vector WhirTerminalWire.vector_length,
    show WhirTerminalWire.tag.length = 34 by decide +kernel,tail]
  have scale : (ordinal (4+d.shape.extra)).length + (4+d.shape.extra)*8 = 33 := by
    rw [width]
    rfl
  rw [scale,show (terminal d).registry.length = d.bank.size from rfl]
  omega

def headSize (m k : ℕ) := 1730 + m*2724 + top k

def spent (m n k off src : ℕ) :=
  let base := headSize m k
  let events := schedule n k off
  fee m 1730 + bytesIn base events + (last base events + tail src + 41 + 1233)

def finalSize (m n k off src : ℕ) :=
  last (headSize m k) (schedule n k off) + tail src + 1378

set_option maxRecDepth 8192 in
theorem rotation :
    2620 + spent 3 20 18 1538 18 = 58636334 ∧ finalSize 3 20 18 1538 18 = 439780 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem switching :
    2620 + spent 5 10 13 21763 25 = 6790411 ∧ finalSize 5 10 13 21763 25 = 151409 := by
  decide +kernel

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionWidths
