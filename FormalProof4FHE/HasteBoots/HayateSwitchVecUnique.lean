module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecDecode

@[expose] public section
/-! An output is unique among canonical vectors with sufficient
column agreement and the submitted first replies, independently of the
target check. -/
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
variable {i : Fin 6} {r : Route (plan (E := K) liveRoots a i)}
    (api : Backend) (f : Feed) (b : Registry) (arg : Public) (pf : Proof)
    (src : Source Response r)


def matchesAt (msg : List Raw) :=
  normalized msg ∧ msg.length = 2^depth i * (stage i).K ∧
  (stage i).A ≤ (univ.filter fun j =>
    baseWord liveRoots a i (source i msg) j = observedWord b arg a i j).card ∧
  ∃ z, Packet.points src api f (beginAt api b.rest arg) = some z ∧
    flatten (HayateSwitch.read (idx i) z (embed K (source i msg))) =
      (pf.rounds.val.headD empty).answers.val.map value

theorem candidate_iff (ok : preflight r arg pf) (x : BaseTable i) (z : Samples i K) :
    x ∈ candidates b arg pf a i z ↔
    (stage i).A ≤ (univ.filter fun j =>
      baseWord liveRoots a i x j = observedWord b arg a i j).card ∧
    flatten (HayateSwitch.read (idx i) z (embed K x)) =
      (pf.rounds.val.headD empty).answers.val.map value := by
  have eq : flatten (packet r arg pf).answers =
      (pf.rounds.val.headD empty).answers.val.map value := by
    obtain ⟨y,ys,h,_,e⟩ := first_round ok
    rw [h]
    exact e
  rw [← eq]
  simp only [candidates,chosen,parents,near,mem_filter,mem_univ,true_and,baseWord]
  refine and_congr ?_ (flatten_inj (t := (stage i).samples) (d := depth i)).eq_iff.symm
  apply iff_of_eq
  congr 3

theorem decodeAt_unique (ok : preflight r arg pf) (msg : List Raw)
    (out : decodeAt api f b arg pf src = some msg) :
    matchesAt api f b arg pf src msg ∧
      ∀ other, matchesAt api f b arg pf src other → other = msg := by
  obtain ⟨z,hz,x,eq,rfl⟩ := (decodeAt_iff _ _ _ _ _ _ _).mp out
  constructor
  · obtain ⟨nearby,answers⟩ := (candidate_iff b arg pf ok x z).mp (by rw [eq]; simp)
    rw [matchesAt,source_rows]
    exact ⟨rows_normalized x,rows_size x,nearby,z,hz,answers⟩
  rintro other ⟨norm,size,count,z',hz',resp⟩
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  have mem := (candidate_iff b arg pf ok (source i other) z).mpr ⟨count,resp⟩
  rw [eq,mem_singleton] at mem
  exact (rows_source other size norm).symm.trans (congrArg rows mem)

theorem decodeAt_spec (ok : preflight r arg pf) (msg : List Raw) :
    decodeAt api f b arg pf src = some msg ↔
      matchesAt api f b arg pf src msg ∧
      ∀ other, matchesAt api f b arg pf src other → other = msg := by
  refine ⟨decodeAt_unique api f b arg pf src ok msg,?_⟩
  rintro ⟨⟨norm,size,count,z,hz,ans⟩,unique⟩
  apply (decodeAt_iff _ _ _ _ _ _ _).mpr
  refine ⟨z,hz,source i msg,?_,rows_source msg size norm⟩
  ext y
  rw [mem_singleton]
  refine (candidate_iff b arg pf ok y z).trans ?_
  constructor
  · rintro ⟨agree,resp⟩
    have eq := unique (rows y) (by
      rw [matchesAt,source_rows]
      exact ⟨rows_normalized y,rows_size y,agree,z,hz,resp⟩)
    exact (source_rows y).symm.trans (congrArg (source i) eq)
  intro hy
  subst y
  exact ⟨count,ans⟩

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
