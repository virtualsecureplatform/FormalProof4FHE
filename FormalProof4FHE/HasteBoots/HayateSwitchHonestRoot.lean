module
public import FormalProof4FHE.HasteBoots.HayateSwitchFullTree

@[expose] public section
/-! The complete tree of a projected Goldilocks table determines its
entire frozen oracle. Successful extraction then returns the original table,
all the claimed targets and all of the sampled first-round evaluations. -/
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

open HayateGoldSix NativeFields Plan

variable {b : Registry} {H : Hash} {names : Names} {f : Feed} {style : Metadata}
    {s : Cursor} {d : ℕ} {p q : Plan K}
namespace Honest


variable {a : Setup} {i : Fin 6} {msg : BaseTable i}

theorem size : ∀ j, (stage j).N = 2^(stage j).N.log2 := by decide +kernel

def columns (a : Setup) (i : Fin 6) (msg : BaseTable i) (j : ℕ) : Column (2^depth i) :=
  fun u => gold (baseWord liveRoots a i msg
    ⟨j%(stage i).N,Nat.mod_lt _ ((params i).1.trans_le (params i).2.1)⟩ (bitIndex _ u))

def commit (H : Hash) (a : Setup) (i : Fin 6) (msg : BaseTable i) :=
  root H (columns a i msg) (stage i).N.log2

def keys (H : Hash) (a : Setup) (i : Fin 6) (msg : BaseTable i) :=
  tree H (columns a i msg) (stage i).N.log2

theorem key_count (H : Hash) (a : Setup) (i : Fin 6) (msg : BaseTable i) :
    (keys H a i msg).length + 1 = 2 * (stage i).N := by
  rw [keys,length,pow_succ,← size,Nat.mul_comm]

theorem original (log : Stored b H (keys H a i msg)) :
    base b (plan (E := K) liveRoots a i) (commit H a i msg) =
      baseWord liveRoots a i msg := by
  refine funext fun (j : Col i) => funext fun (r : Bits (depth i)) => ?_
  change WhirMultiProof.baseValue
    (Backend.frozen (2^depth i) b.cache (root H (columns a i msg) (stage i).N.log2)
      (stage i).N.log2 j.val ((bitIndex (depth i)).symm r)) = _
  rw [read (cols := columns a i msg) log (by rw [← size]; exact j.isLt)]
  simp only [columns,gold_eq,Equiv.apply_symm_apply,Nat.mod_eq_of_lt j.isLt]

variable {r : Route (plan (E := K) liveRoots a i)} {pf : Packet r}
    {src : Source Response r} {api : Backend} {role : Bool}

theorem recovered (ok : Good liveRoots a) (log : Stored b H (keys H a i msg))
    (rooted : pf.style.roots 0 = commit H a i msg)
    (ex : pf.found src api f role b) :
    targets pf.weights (embed K msg) = pf.targets ∧
    ∃ z, Packet.points src api f (pf.start api.hash b.rest role) = some z ∧
      chosen liveRoots a i (pf.firstWord b) z pf.answers = {msg} ∧
      extract liveRoots a i (pf.firstWord b) z pf.answers = some msg ∧
      HayateSwitch.read (idx i) z (embed K msg) = pf.answers := by
  obtain ⟨z,query,u,single,ex,eq⟩ := ex
  have mem : u ∈ chosen liveRoots a i (pf.firstWord b) z pf.answers := by
    rw [single]; simp
  obtain ⟨parent,values⟩ := (@mem_filter _ (fun x : BaseTable i =>
    HayateSwitch.read (idx i) z (embed K x) = pf.answers)
    (fun _ => Fintype.decidablePiFintype _ _) _ _).mp mem
  have word : pf.firstWord b = baseWord liveRoots a i msg := by
    rw [Packet.firstWord,rooted,original log]
  rw [word] at parent
  obtain rfl := honest_parent ok msg parent
  exact ⟨eq,z,query,single,ex,values⟩


end Honest

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
