module
public import FormalProof4FHE.HasteBoots.HayateJointWorld

@[expose] public section
/-! Permit an arbitrary finite number of output bytes per
reversible query to the actual stream. The simulation uses the same
suffix for the verifier and all adversary queries at an address. -/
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

abbrev Long (L n : ℕ) (R : Type) [Fintype R] [DecidableEq R] :=
  HayateWide.Reversible.Circuit (Experiment.Address (Outer L)) (Hash L) (Fin n → Byte) R

def oracle (L n : ℕ) (w : World) : Address L → Fin n → Byte :=
  fun x i => shake w (bytes L x) i.val

def shorten (adv : Long L n R) (u : Single.Xof.Tails L n) : Prover L R where
  init := adv.init
  small := adv.small
  query j x v := adv.query j x (Single.Xof.fill u (rekey L x) v)
  step := adv.step

theorem simulate (adv : Long L n R) (w : World) (q : ℕ) :
    run (shorten adv (Single.Xof.suffix L n w)) (table L w) q =
      run adv (oracle L n w) q := by
  have eq (x : Address L) :
      Single.Xof.fill (Single.Xof.suffix L n w) (rekey L x) (table L w x) = oracle L n w x :=
    Single.Xof.fill_eq w (rekey L x)
  induction q with
  | zero => rfl
  | succ q ih =>
    have he : HayateWide.Reversible.answer ((shorten adv (Single.Xof.suffix L n w)).query q) (table L w) =
        HayateWide.Reversible.answer (adv.query q) (oracle L n w) := by
      apply Equiv.ext
      intro z
      simp only [HayateWide.Reversible.answer,Equiv.coe_fn_mk,shorten,eq]
    rw [run,run,ih,he]
    rfl

abbrev Test (L : ℕ) (R : Type) := Single.Extra → PrefixTable L → Output L R → Prop

variable (adv : Long L n R) (q : ℕ) (test : Test L R)

def outcome (w : World) : ℝ :=
  mass (cut (test (Single.Xof.extra w) (table L w)) (run adv (oracle L n w) q))

def chance := ∫ w, outcome adv q test w ∂law

def conditional (u : Single.Xof.Tails L n) (t : PrefixTable L) :=
  mass (cut (test u.2 t) (run (shorten adv u) t q))

theorem condition (w : World) :
    outcome adv q test w = conditional adv q test (Single.Xof.suffix L n w) (table L w) := by
  rw [conditional,simulate]
  rfl

theorem integrable : Integrable (outcome adv q test) law := by
  rw [funext (condition adv q test)]
  exact Single.Xof.integrable _ (Single.Xof.measurable_suffix L n)
    (fun u t => conditional adv q test u ((permute L).symm t))

theorem sameAverage {Y : Type} {a b : Fintype Y} {f g : Y → ℝ} (eq : ∀ y, f y = g y) :
    @mean Y a f = @mean Y b g := by
  cases Subsingleton.elim a b
  rw [funext eq]

theorem average :
    chance adv q test = ∫ w, probability (shorten adv (Single.Xof.suffix L n w)) q
      (test (Single.Xof.extra w)) ∂law := by
  rw [chance,funext (condition adv q test)]
  have eq := disintegrate (L := L) _ (Single.Xof.measurable_suffix L n)
    (conditional adv q test) (Single.Xof.suffix_eq L n)
  refine eq.trans ?_
  apply congrArg (fun g : World → ℝ => ∫ w, g w ∂law)
  funext w
  unfold probability
  apply sameAverage
  intro t
  rfl

theorem setup (adv : Setup → Long L n R) (test : Setup → Test L R) :
    (mean fun a => chance (adv a) q (test a)) =
      ∫ w, mean (fun a => probability (shorten (adv a) (Single.Xof.suffix L n w)) q
        (test a (Single.Xof.extra w))) ∂law := by
  simp only [average]
  exact Single.Xof.average_int _ (Single.Xof.measurable_suffix L n)
    (fun a u => probability (shorten (adv a) u) q (test a u.2))

end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
