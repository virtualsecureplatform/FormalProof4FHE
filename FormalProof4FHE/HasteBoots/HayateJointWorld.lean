module
public import FormalProof4FHE.HasteBoots.HayateJointCapacity
public import FormalProof4FHE.HasteBoots.HayateSwitchXofAll

@[expose] public section
/-! Represent the entire bounded input universe in one random
byte stream per input. Reindexing the finite prefixes preserves their
joint distribution and all values outside the prefix. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open NativeRootMessage (Digest)
open Wire (Bytes)
open Wire.Replay
open PublicCoin (Response)
open InputIndexedOracle (World Byte law shake)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open Circuit.Replay
open HayateWide.Reversible (run probability)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace ByteOracle.Xof
variable {L n q k dense : ℕ} {m : Rotation k} {s : Key k}
    {R : Type} [Fintype R] [DecidableEq R]

abbrev PrefixTable (L : ℕ) := Reversible.Whole (Outer L) (Hash L)
abbrev Output (L : ℕ) (R : Type) := Reversible.Output (Outer L) (Hash L) R

def rekey (L : ℕ) : Address L ≃ Single.Address L :=
  (Equiv.sumAssoc Digest (Outer L) (Hash L)).trans
    (Equiv.sumCongr (Equiv.refl Digest) (Equiv.sumCompl mark))

def permute (L : ℕ) : PrefixTable L ≃ Single.Table L :=
  Equiv.arrowCongr (rekey L) (Equiv.refl Response)

def table (L : ℕ) (w : World) : PrefixTable L := (permute L).symm (Single.Xof.table L w)

theorem input (x : Address L) : Single.Xof.input L (rekey L x) = bytes L x := rfl

theorem at_byte (w : World) (x : Address L) (i : Fin (responseWords*8)) :
    table L w x i = shake w (bytes L x) i.val := rfl

theorem digests (w : World) (x : Hash L) :
    Reversible.hashes (table L w) x = Single.Xof.hash w (enc L x) := by
  funext j
  rw [Reversible.hashes,Single.leading,at_byte]
  simp only [Single.Xof.hash,InputIndexedOracle.block,Nat.zero_add,Fin.val_castAdd]
  rfl

theorem draws (L : ℕ) (w : World) :
    Experiment.pcs (Reversible.draws (table L w)) = Single.draws (Single.Xof.table L w) := rfl

theorem circuit (w : World) (x : Outer L) :
    Experiment.outer (Reversible.draws (table L w)) x =
      InputIndexedOracle.block w (outer L x) 0 (576*8) := by
  funext j
  simp only [Experiment.outer,Experiment.shorten,HayateQuantumFold.firstBytes,
    Reversible.draws,at_byte,InputIndexedOracle.block,Nat.zero_add]
  rfl

theorem uniform (v : PrefixTable L → ℝ) :
    (∫ w, v (table L w) ∂law) = mean v := by
  rw [HayateRandomTape.reindex (permute L) v]
  exact Single.Xof.uniform (fun t => v ((permute L).symm t))

theorem disintegrate {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (rest : World → S) (ms : Measurable rest) (f : S → PrefixTable L → ℝ)
    (fixed : ∀ w y, rest (HayateSplice.splice Single.Xof.core (w,y)) = rest w) :
    (∫ w, f (rest w) (table L w) ∂law) = ∫ w, mean (f (rest w)) ∂law := by
  calc
    _ = ∫ w, mean (fun t => f (rest w) ((permute L).symm t)) ∂law :=
      Single.Xof.disintegrate rest ms (fun u t => f u ((permute L).symm t)) fixed
    _ = _ := congrArg (fun g : World → ℝ => ∫ w, g w ∂law)
      (funext fun w => (HayateRandomTape.reindex (permute L) (f (rest w))).symm)

end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
