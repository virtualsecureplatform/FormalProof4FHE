module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecVerifier

@[expose] public section
/-! Interpret the original row-major message and the submitted
vectors. Claims concern the actual target and answer lists after field
decoding. No transcript digest or oracle word supplied by the submitter
is used as a substitute for the original table. -/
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
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}

open WhirMultiProof (baseValue)
variable {i : Fin 6} {r : Route (plan (E := K) liveRoots a i)}
    (api : Backend) (f : Feed) (rest : SetupTail) (msg : List Raw)
    (arg : Public) (pf : Proof)


def source (i : Fin 6) (msg : List Raw) : BaseTable i := fun j b =>
  baseValue (msg[((bitIndex _).symm b).val * (stage i).K + j.val]?.getD 0)

theorem source_index (i : Fin 6) (row : Fin (2^depth i)) (j : Fin (stage i).K)
    (size : msg.length = 2^depth i * (stage i).K) :
    ∃ u, msg[row.val * (stage i).K + j.val]? = some u ∧
      source i msg j (bits row) = baseValue u := by
  have lt : row.val * (stage i).K + j.val < msg.length := by
    rw [size]
    exact (Nat.add_lt_add_left j.isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ row.isLt)
  change ∃ u, _ ∧ source i msg j (bitIndex _ row) = baseValue u
  simp only [source,Equiv.symm_apply_apply,List.getElem?_eq_getElem lt,Option.getD_some]
  exact ⟨_,rfl,rfl⟩

def totals (i : Fin 6) (msg : List Raw) (arg : Public) :=
  targetsOrder (HayateSwitch.targets (elems (stage i).K arg.weights) (embed K (source i msg)))

def exactClaims (src : Source Response r) :=
  totals i msg arg = arg.targets.map value ∧
  ∃ z, Packet.points src api f (beginAt api rest arg) = some z ∧
    flatten (HayateSwitch.read (idx i) z (embed K (source i msg))) =
      (pf.rounds.val.headD empty).answers.val.map value

theorem accurate_iff (src : Source Response r) (ok : preflight r arg pf) :
    Honest.accurate (source i msg) (packet r arg pf) src api f rest arg.role ↔
      exactClaims api f rest msg arg pf src := by
  have start : (packet r arg pf).start api.hash rest arg.role = beginAt api rest arg := by
    rw [Packet.start,header ok]
    rfl
  have claim : targetsOrder (packet r arg pf).targets = arg.targets.map value := target_order ok.1
  have reply : flatten (packet r arg pf).answers =
      (pf.rounds.val.headD empty).answers.val.map value := by
    obtain ⟨x,xs,h,_,e⟩ := first_round ok
    rw [h]
    exact e
  rw [Honest.accurate,exactClaims,start,← claim,← reply]
  refine and_congr (targetsOrder_inj (d := depth i)).eq_iff.symm ?_
  exact exists_congr fun _ => and_congr Iff.rfl
    (flatten_inj (t := (stage i).samples) (d := depth i)).eq_iff.symm

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
