module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeVeil

@[expose] public section
/-! Derive the folded opening from independent table symbols, row claims and pads. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeRows
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirStageReader (Spec Message read pre)
open WhirStageWire (masked)
open WhirLiftCache (Groups)
open WhirMainStages (opening)
open WhirHonestCompleteColumns (Data Bound)
open WhirMultiProof (extValue baseValue)
open WhirPulled (lift)
open WhirAuxLinear (poly combine)
open WhirJointBatch (main)
open WhirFoldTransfer (layout)
open WhirHonestCompleteRows (Encoded evaluate)
open WhirHonestNativeVeil (Tail otp bytes rhs decode linear)
open WhirHonestNativeFold (fold blind symbol row opened eval)
open WhirLiftBatch (unblind)
noncomputable section

structure Polys (r : ℕ) where
  mask : ℕ → K
  rows : Fin r → ℕ → K
  tail : Tail
  tails : Fin r → Tail
  pad : K
  pads : Fin r → K

variable {r p g : ℕ} (d : Polys r) (G : Groups g r) (src : Data G)

def point (b : Fin (2^19)) (j : Fin 2) := main.xs (layout 19 1 (b,j))

structure Stored : Prop where
  mask : ∀ (b : Fin (2^19)) j, extValue (fun k => src.mask b.val k j) =
    symbol d.mask (combine d.tail) (point b j)
  rows : ∀ i (b : Fin (2^19)) j, lift (baseValue (src.vals (G.row i).1 b.val (G.row i).2 j)) =
    symbol (d.rows i) (combine (d.tails i)) (point b j)

variable (pr : Digest) (cfg : Spec p r) (msg : Message cfg)
local notation "t" => msg.out.fold.xs
local notation "D" => read cfg pr (pre cfg msg)
local notation "B" => opening cfg msg pr

structure Issued : Prop where
  suffix : msg.suffix = bytes t d.tail d.tails d.pad d.pads
  pad : msg.rhs = extValue (otp t d.pad d.pads)
  mask : unblind (D).init d.pad = row B d.mask (combine d.tail)
  rows : ∀ i, unblind (masked D i) (d.pads i) = row B (d.rows i) (combine (d.tails i))

theorem tail (h : Issued d pr cfg msg) (z : K) :
    (poly (B).tail).eval z = blind t (combine d.tail) (fun i => combine (d.tails i)) z := by
  change (poly (WhirMainStages.tailOf msg.suffix)).eval z = _
  rw [h.suffix,decode,linear]

theorem encoded (w : World) (roots : Bound G src w) (store : Stored d G src)
    (h : Issued d pr cfg msg) :
    Encoded pr w cfg msg G src (fold t d.mask d.rows) := by
  refine ⟨roots,?_,?_⟩
  · change unblind ((D).init + WhirAgreement.mix (masked D) t) msg.rhs = _
    rw [h.pad,rhs]
    exact opened t d.mask d.rows (combine d.tail) (fun i => combine (d.tails i)) B
      (D).init (masked D) d.pad d.pads h.mask h.rows (tail d pr cfg msg h)
  · intro b j
    unfold WhirHonestCompleteRows.combine evaluate
    simp only [store.mask,store.rows,tail d pr cfg msg h]
    exact (eval t d.mask d.rows (combine d.tail) (fun i => combine (d.tails i)) (point b j)).symm

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeRows
