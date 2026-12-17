module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeReplies
import all Init.Data.String.Defs

@[expose] public section
/-! Frame the collector record canonically in bounded pieces. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeFrames
open InputIndexedOracle NativeTranscript
open TranscriptFrame (Frame Valid lengthLimit)
open WhirHonestCommitPlan (Gap)

def label := utf8 "HasteBoots v13 lookup replay"
def chunk (bs : Input) : Frame := ⟨1,label,bs⟩

def splitBytes (bs : Input) : List Frame :=
  if bs.length ≤ 65536 then [chunk bs]
  else chunk (bs.take 65536) :: splitBytes (bs.drop 65536)
termination_by bs.length
decreasing_by rw [List.length_drop]; omega

theorem valid (bs : Input) : ∀ f ∈ splitBytes bs, Valid f := by
  induction bs using splitBytes.induct with
  | case1 bs h =>
    rw [splitBytes,ite_eq_left h]
    intro f mem
    rw [List.mem_singleton.mp mem]
    exact ⟨show label.length < lengthLimit by decide,h.trans_lt (by decide)⟩
  | case2 bs h ih =>
    rw [splitBytes,ite_eq_right h]
    intro f mem
    rcases List.mem_cons.mp mem with eq|mem
    · rw [eq]
      exact ⟨show label.length < lengthLimit by decide,(List.length_take_le 65536 bs).trans_lt (by decide)⟩
    exact ih f mem

def gap (bs : Input) : Gap := ⟨splitBytes bs,valid bs⟩
def join (fs : List Frame) : Input := fs.flatMap Frame.message

theorem roundtrip (bs : Input) : join (splitBytes bs) = bs := by
  induction bs using splitBytes.induct with
  | case1 bs h =>
    rw [splitBytes,ite_eq_left h]
    exact List.append_nil bs
  | case2 bs h ih =>
    rw [splitBytes,ite_eq_right h]
    change bs.take 65536 ++ join (splitBytes (bs.drop 65536)) = bs
    rw [ih,List.take_append_drop]

def parse (fs : List Frame) : Option Input :=
  if splitBytes (join fs) = fs then some (join fs) else none

theorem read (bs : Input) : parse (gap bs).frames = some bs := by
  simp only [parse,gap,roundtrip,ite_true]

end FormalProof4FHE.HasteBoots.WhirHonestNativeFrames
