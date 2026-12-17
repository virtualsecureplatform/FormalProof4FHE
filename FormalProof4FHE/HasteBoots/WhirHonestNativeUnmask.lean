module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeBlinding

@[expose] public section
/-! Compute the pad of each physical row from the terms of the decoded
packet. No independence of the row challenges is needed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeUnmask
open InputIndexedOracle NativeTranscript
open WhirHonestNativeBlinding (Blinding tails bundle Sent)
open WhirHonestNativeVeil (otp bytes)
open WhirHonestNativeSymbols (Source polys)
open WhirHonestNativeFold (symbol row)
open WhirHonestEncodedReader (Encoded Data)
open WhirJointSource (Values up)
open WhirStageWire (Batch masked terms)
open WhirJointWeights (actual compress)
open WhirLiftBatch (unblind)
open WhirAuxLinear (combine)
open WhirOtp (Memory pad rowPad)
open WhirGoldFour (K)
noncomputable section

variable {r t : ℕ} (v : Blinding r) (xs : Values r) (a : Memory) (b : Batch r t)

def pads (i : Fin r) := rowPad a b.beta (terms b) i.val
def source : Source r := ⟨xs,v.rows,v.mask,v.tail,pad a b.offset,pads a b⟩
def bank : Data r := ⟨xs,bundle v,WhirHonestNativeBlinding.bounded v⟩
def Claims := ∀ i j, actual 18 b.pkt.weights (up xs i) j = (b.pkt.claims i j).read a

theorem scalar (h : Claims xs a b) (i : Fin r) :
    (unblind (masked b i) (pads a b i)).2.1 =
      WhirBooleanRows.dot 18 (up xs i) (compress b.pkt.weights b.beta) := by
  have eq := WhirStageWire.unmasked_eq {b with mem := a} i
  refine eq.trans ?_
  rw [WhirStageRows.aggregate_eq,WhirJointWeights.linear]
  exact congrArg (fun f => combine f b.beta) (funext (h i)).symm

theorem word (h : Encoded (bank v xs) b) (i : Fin r) (j : Fin (2^20)) :
    b.word i j = symbol (up xs i) (combine (tails v i)) (WhirJointBatch.main.xs j) := by
  rw [h.1,bank,WhirHonestCodeword.evaluate]
  unfold bundle symbol
  rw [WhirAuxLinear.evaluate]
  rfl

theorem deep (h : Encoded (bank v xs) b) (i : Fin r) (j : Fin 2) :
    b.deep i j = symbol (up xs i) (combine (tails v i)) (b.alpha j) := by
  rw [h.2,bank,← WhirHonestDeep.computed]
  unfold bundle symbol
  rw [WhirAuxLinear.evaluate]

private theorem dot (d : ℕ) (x y : ℕ → K) :
    WhirBooleanRows.dot d x y = WhirSharedSumcheck.dot (2^d) x y := rfl

theorem unmasked (h : Encoded (bank v xs) b) (ok : Claims xs a b)
    (o : WhirMainInner.Batch) (hw : o.weights = compress b.pkt.weights b.beta)
    (ha : o.alpha = b.alpha) (i : Fin r) :
    unblind (masked b i) (pads a b i) = row o (up xs i) (combine (tails v i)) := by
  apply Prod.ext
  · exact funext (word v xs b h i)
  apply Prod.ext
  · dsimp only [row]
    rw [hw,← dot]
    exact scalar xs a b ok i
  · unfold row
    rw [ha]
    exact funext (deep v xs b h i)

variable {p : ℕ} (cfg : WhirStageReader.Spec p r) (msg : WhirStageReader.Message cfg)
    (pr : NativeRootMessage.Digest)
local notation "D" => WhirStageReader.read cfg pr (WhirStageReader.pre cfg msg)
local notation "T" => msg.out.fold.xs

def Paid := WhirOtp.residual a (WhirOtp.wire (D).offset (D).beta (terms D) T) msg.rhs = 0

theorem payment (ok : Paid a cfg msg pr) :
    msg.rhs = pad a (D).offset + ∑ i, T i * pads a D i :=
  (WhirOtp.check_iff _ _ _ _ _ _).mp ((WhirOtp.recorded _ _ _).mp ok)

theorem frame (ok : Paid a cfg msg pr) (h : Sent v cfg msg) :
    msg.suffix = bytes T v.tail (tails v) (pad a (D).offset) (pads a D) ∧
    msg.rhs = WhirMultiProof.extValue (otp T (pad a (D).offset) (pads a D)) := by
  constructor
  · unfold Sent WhirHonestNativeBlinding.suffix at h
    rw [h,payment a cfg msg pr ok]
    rfl
  · rw [WhirHonestNativeVeil.rhs]
    exact payment a cfg msg pr ok

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeUnmask
