module
public import FormalProof4FHE.HasteBoots.WhirHonestPayload

@[expose] public section
/-! Assemble the two stage frames in transmission order and recover
the individual row claims by decoding their actual byte positions. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStageFrames
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirGoldFour (K)
open WhirStageReader (Spec gpSize bpSize read)
open WhirStageWire (rowFrame crossFrame frame_length assemble decode_frame)
open WhirHonestPayload (Source values cross Consistent)
open WhirRowReplay (stride)
open WhirLiftPhysical (tag)
open WhirJointSource (up)
open WhirJointWeights (actual)
noncomputable section

variable {p r : ℕ} (cfg : Spec p r) (pr : Digest)

structure Bytes where
  head : Input
  receipt : Input
  rest : Input
  size : head.length = cfg.headBytes
  width : receipt.length = stride pr tag

variable (s : Source cfg.book) (a : Memory) (gamma : K) (b : Bytes cfg pr)

def first := b.head ++ rowFrame cfg.shape (values cfg.book s a)
def second := (first cfg pr s a b ++ b.receipt) ++
  crossFrame cfg.shape (cross cfg.book s a gamma)
def bytes := second cfg pr s a gamma b ++ b.rest

theorem decoded :
    let xs := bytes cfg pr s a gamma b
    (read cfg pr xs).pkt = assemble cfg.book (values cfg.book s a)
      (cross cfg.book s a gamma) (cfg.gamma xs) := by
  have h : (first cfg pr s a b).length = gpSize cfg := by
    rw [first,List.length_append,rowFrame,frame_length,b.size]
    rfl
  have k : (second cfg pr s a gamma b).length = bpSize cfg pr := by
    rw [second,List.length_append,List.length_append,h,b.width,crossFrame,frame_length]
    rfl
  have u : (bytes cfg pr s a gamma b).take (gpSize cfg) = first cfg pr s a b := by
    rw [bytes,second,List.append_assoc,List.append_assoc,← h,List.take_left]
  have v : (bytes cfg pr s a gamma b).take (bpSize cfg pr) = second cfg pr s a gamma b := by
    rw [bytes,← k,List.take_left]
  dsimp only [WhirStageReader.read]
  rw [u,v,second,first,rowFrame,crossFrame,decode_frame,decode_frame]

theorem claims (ok : Consistent cfg.book s a gamma)
    (challenge : cfg.gamma (bytes cfg pr s a gamma b) = gamma) (i : Fin r) (j : Fin (cfg.t+1)) :
    let pkt := (read cfg pr (bytes cfg pr s a gamma b)).pkt
    actual 18 pkt.weights (up s.v i) j = (pkt.claims i j).read a := by
  dsimp only
  rw [decoded,challenge]
  exact WhirHonestPayload.claims cfg.book s a gamma ok i j

theorem sampled (msg : WhirStageReader.Message cfg) {w : World} {log : List Observation}
    (run : WhirStageReader.Sampled cfg msg pr w log)
    (challenge : cfg.gamma (WhirStageReader.pre cfg msg) = gamma)
    (ok : Consistent cfg.book s a gamma)
    (rows : msg.values = values cfg.book s a) (missing : msg.cross = cross cfg.book s a gamma)
    (i : Fin r) (j : Fin (cfg.t+1)) :
    let pkt := (read cfg pr (WhirStageReader.pre cfg msg)).pkt
    actual 18 pkt.weights (up s.v i) j = (pkt.claims i j).read a := by
  have parsed := WhirStageReader.parseStages_sampled cfg msg run
  have eq := WhirStageReader.checkedPacket cfg pr _ _ _ parsed
  dsimp only
  rw [eq,challenge,rows,missing]
  exact WhirHonestPayload.claims cfg.book s a gamma ok i j

end
end FormalProof4FHE.HasteBoots.WhirHonestStageFrames
