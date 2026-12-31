module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryEncoded

@[expose] public section
/-! Replace the abstract vector opening calls in the
registered PQ128 event by returns of the extracted joint method,
keeping the same auxiliary evidence and query budget. -/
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
open Circuit.Replay (PacketAt)
open WhirTableSlots (Tables)
open HayateConsistency (Log agrees)
open HayatePayload (Stream)
variable {a : Setup} {i : Fin 6} {goal : Circuit.Statement k → Prop} {role : Spec i k goal}



namespace Executed

variable {main : Bool} {task : Spec (Vectors.index main) k goal}

open Submitted (hits)

def run (main : Bool) {task : Spec (Vectors.index main) k goal}
    (scanner : task.Scanner a (Outer L))
    (ns : Output L R → Fin task.schedule.length → Outer L) (w : World) (z : Output L R)
    (dense : ℕ) (names : Names) (keys : List (Hash L)) (c : Circuit.Statement k)
    (page : Stream) (bs : Bytes) :=
  ∃ (p : task.Paper) (e : Cursor) (t cap : ℕ) (fit : cap < 2^64)
    (width : Fin 1024) (d : Vectors.Pending t width) (pf : Vectors.Proof),
    Library.Release.encoded a (backend (Single.Xof.hash w)) (Single.Xof.feed w)
      (Parameters.tail a) main fit d bs e.state e ∧
    Vectors.codec.read bs = some (pf,[]) ∧ Vectors.registered d pf dense ∧
    ∃ h : Vectors.Dimensions d pf cap, ∃ eq : Vectors.target h (Vectors.index main) = p.target,
    let u := Vectors.tables d pf
    let lab := PublicRows.assign (d.total.trans (congrArg Sigma.fst eq)) (task.pub c)
    names = e.names ∧ hits L keys e.queries ∧
    hits L keys (Directory.queries u h.valid fit (Single.Xof.hash w)) ∧
    PublicRows.trusted a (Vectors.index main) u h.valid (Single.Xof.hash w)
      (enc L) (receipt w keys) lab ∧
    p.checked a (List.ofFn (response L w ∘ ns z)) c page ∧
    scanner.observed ns (response L w) z (enc L) (receipt w keys) u p

omit [Fintype R] [DecidableEq R] in
theorem run_iff {scanner : task.Scanner a (Outer L)}
    {ns : Output L R → Fin task.schedule.length → Outer L} {w : World} {z : Output L R}
    {names : Names} {keys : List (Hash L)} {c : Circuit.Statement k} {page : Stream} {bs : Bytes}

    : run main scanner ns w z dense names keys c page bs ↔
      Submitted.run main scanner ns w z dense names keys c page bs := by
  simp only [run,Submitted.run,Library.Release.encoded_done]

variable (adv : Setup → Long L n R)
    (log : ∀ a, OutputLog L R a m s) (dense q : ℕ)


def failure : Event L R := fun a w z =>
  let f := Reversible.draws (table L w)
  let v := log a
  ∃ keys : List (Hash L), keys.length ≤ 2^40 ∧ v.log f z = receipt w keys ∧
    ((v.judge (Parameters.tail a)).halted f z ∨
      ∃ (c : Circuit.Statement k) (page : Stream) (rotation switching : Bytes),
        run true v.rot v.first w z dense (v.mainDraws z) keys c page rotation ∧
        run false v.sw v.second w z dense (v.keyDraws z) keys c page switching ∧
        (HayateSecurity.fails c ∨ HayateExtractor.recover c = none))


omit [Fintype R] [DecidableEq R] in
theorem same : failure log dense = Submitted.failure log dense := by
  funext a w z
  simp only [failure,Submitted.failure,run,Submitted.run,Library.Release.encoded_done]

theorem sound (one : m.independent) (two : s.independent) (hq : q ≤ 2^64+2^40) :
    risk adv q (failure log dense) ≤ 1 / (2:ℝ)^128 := by
  rw [same]
  exact Submitted.sound adv log dense q one two hq

theorem protocol16 (b : HayateNative.Batch) (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.fused b g) (Spec.switching b h .fused))
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v dense) ≤ 1 / (2:ℝ)^128 :=
  sound adv v dense q (Spec.fused_independent b g) (Spec.switching_independent b h _) hq

theorem protocol17 (b : HayateNative.Batch) (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.prefixed b g) (Spec.switching b h .prefixed))
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v dense) ≤ 1 / (2:ℝ)^128 :=
  sound adv v dense q (Spec.prefixed_independent b g) (Spec.switching_independent b h _) hq

theorem one16 (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.single16 g) (Spec.singleSwitch h .fused))
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v dense) ≤ 1 / (2:ℝ)^128 :=
  sound adv v dense q (Spec.single16_independent g) (Spec.singleSwitch_independent h _) hq

theorem one17 (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.single17 g) (Spec.singleSwitch h .prefixed))
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v dense) ≤ 1 / (2:ℝ)^128 :=
  sound adv v dense q (Spec.single17_independent g) (Spec.singleSwitch_independent h _) hq


end Executed
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
