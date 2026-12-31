module
public import FormalProof4FHE.HasteBoots.HayateSwitchXofBytes
public import FormalProof4FHE.HasteBoots.HayateSwitchByteExtraction

@[expose] public section
/-! A query can use any finite output length, including more than
the verifier's initial read. Fix all later bytes and compile the query
to the smaller table without changing a single output amplitude. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 240000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateProbeFinding (Rule)
open HayateDatabase (cache)
open HayateAverage (mean)
open Quantum OracleSpec

variable {X V B : Type} {a : Setup} {q : ℕ}
open HayateClean (Work)
open HayateWide (Reads)
open HayateWire (contents)

namespace Single

namespace Xof
open InputIndexedOracle (World Coordinate law shake)
open HayateSplice (splice)
open MeasureTheory
open HayateWave (mass cut)
open HayateTape (Word)
variable {L k : ℕ}

open HayateWide.Reversible (Circuit run probability)
variable {R : Type} [Fintype R] [DecidableEq R]


abbrev Prover (L k : ℕ) (R : Type) [Fintype R] [DecidableEq R] :=
  Circuit Digest (Other L) (Fin k → Byte) R

def oracle (L k : ℕ) (w : World) : Address L → Fin k → Byte :=
  fun x i => shake w (input L x) i.val

abbrev Tails (L k : ℕ) := (Address L → Fin k → Byte) × Extra

def suffix (L k : ℕ) (w : World) : Tails L k :=
  (fun x i => shake w (input L x) (responseWords*8 + i.val),extra w)

theorem measurable_suffix (L k : ℕ) : Measurable (suffix L k) := by
  apply Measurable.prodMk _ measurable_extra
  unfold shake
  fun_prop

theorem suffix_eq (L k : ℕ) (w y : World) :
    suffix L k (splice core (w,y)) = suffix L k w := by
  refine Prod.ext ?_ (extra_eq w y)
  funext x i
  exact outside _ _ _ _ (by omega)

def fill (u : Tails L k) (x : Address L) (raw : Response) (i : Fin k) : Byte :=
  if h : i.val < responseWords*8 then raw ⟨i.val,h⟩ else u.1 x ⟨i.val-responseWords*8,by omega⟩

theorem fill_eq (w : World) (x : Address L) :
    fill (suffix L k w) x (table L w x) = oracle L k w x := by
  funext i
  unfold fill
  split
  · rfl
  simp only [suffix,oracle,Nat.add_sub_of_le (by omega : responseWords*8 ≤ i.val)]

variable (p : Prover L k R)

def short (u : Tails L k) : Adversary L R where
  init := p.init
  small := p.small
  query j x v := p.query j x (fill u x v)
  step := p.step

theorem run_eq (w : World) (q : ℕ) :
    run (short p (suffix L k w)) (table L w) q = run p (oracle L k w) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have he : HayateWide.Reversible.answer ((short p (suffix L k w)).query q) (table L w) =
        HayateWide.Reversible.answer (p.query q) (oracle L k w) := by
      apply Equiv.ext
      intro z
      simp only [HayateWide.Reversible.answer,Equiv.coe_fn_mk,short,fill_eq]
    rw [run,run,ih,he]
    rfl


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
