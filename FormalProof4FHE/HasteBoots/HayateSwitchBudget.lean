module
public import FormalProof4FHE.HasteBoots.HayateSwitchBodyCost
public import FormalProof4FHE.HasteBoots.HayateSwitchDecoded

@[expose] public section
/-! Explicit receipt limits for live verifier calls. Include the setup seed,
all weight blocks and their vector digest. Repeated indices need no
special assumption. -/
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


theorem block_count (w : List Sextic) : (blocks w).length = (w.length+255)/256 := by
  unfold blocks Blocks.serial
  rw [List.length_mapIdx]
  induction w using (measure (List.length (α := Sextic))).wf.induction with
  | h xs ih =>
    rw [Blocks.chunks]
    split
    · subst xs; rfl
    · rename_i h
      have := List.length_pos_iff.mpr h
      have lt : (xs.drop 256).length < xs.length := by rw [List.length_drop]; omega
      rw [List.length_cons,ih _ lt,List.length_drop]
      omega

def headerCost (p : Plan K) := 5 + (p.k+255)/256

theorem header_count {r : Route p} (pf : Packet r) (rest : SetupTail) (role : Bool) :
    (pf.start H rest role).queries.length ≤ headerCost p := by
  simp only [Packet.start,List.length_cons,chronological_length]
  simp only [Packet.header,Statement.inputs,trace,List.length_cons,headerCost]
  cases pf.style.mode <;> simp only [List.length_nil,List.length_cons,block_count,
    List.length_map,List.length_ofFn] <;> omega

def hashCost (r : Route p) := headerCost p + (3 + bodyCost r)

theorem complete_cost {r : Route p} {pf : Packet r} {src : Source Response r}
    {enc : r.Format Goldilocks} {api : Backend} {rest : SetupTail} {role : Bool}
    (done : pf.verify src enc api f rest role = .done s) :
    s.queries.length ≤ hashCost r ∧ s.draws.length = Usage.totalDraws r := by
  have use := Usage.opening (s := pf.start api.hash rest role) (api := api) (f := f) pf src enc
  obtain ⟨hashes,draws⟩ := use _ done
  exact ⟨hashes.trans (Nat.add_le_add_right (header_count _ _ _) _),
    draws.trans (Nat.zero_add _)⟩

variable {a : Setup} {api : Backend} {rest : SetupTail}

theorem key_cost {pf : Packet (switching (E := K) liveRoots a)}
    (done : Decoded.verify (a := a) api f rest (.inl pf) = .done s) :
    s.queries.length ≤ 4830 ∧ s.draws.length = 8 := by
  have bound := complete_cost (pf := pf) (src := switchSource liveRoots a)
    (enc := keyFormat liveRoots a) (api := api) (f := f) (rest := rest) (role := false) done
  have counts : hashCost (switching (E := K) liveRoots a) = 4830 ∧
      Usage.totalDraws (switching (E := K) liveRoots a) = 8 := by
    simp only [switching,hashCost,headerCost,bodyCost,treeCost,Usage.totalDraws,Route.cost,plan]
    decide +kernel
  rwa [counts.1,counts.2] at bound

theorem main_cost {pf : Packet (rotation (E := K) liveRoots a)}
    (done : Decoded.verify (a := a) api f rest (.inr pf) = .done s) :
    s.queries.length ≤ 11794 ∧ s.draws.length = 23 := by
  have bound := complete_cost (pf := pf) (src := rotateSource liveRoots a)
    (enc := mainFormat liveRoots a) (api := api) (f := f) (rest := rest) (role := true) done
  have counts : hashCost (rotation (E := K) liveRoots a) = 11794 ∧
      Usage.totalDraws (rotation (E := K) liveRoots a) = 23 := by
    simp only [rotation,hashCost,headerCost,bodyCost,treeCost,Usage.totalDraws,Route.cost,plan]
    decide +kernel
  rwa [counts.1,counts.2] at bound

theorem verify_cost {pf : Decoded a} (done : pf.verify api f rest = .done s) :
    s.queries.length ≤ 11794 ∧ s.draws.length ≤ 23 ∧
    s.queries.length + s.draws.length ≤ 11817 := by
  unfold Decoded at pf
  cases pf with
  | inl pf =>
    obtain ⟨h,e⟩ := key_cost done
    omega
  | inr pf =>
    obtain ⟨h,e⟩ := main_cost done
    omega

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
