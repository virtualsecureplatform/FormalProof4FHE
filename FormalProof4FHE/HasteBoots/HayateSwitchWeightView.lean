module
public import FormalProof4FHE.HasteBoots.HayateSwitchSlice

@[expose] public section
/-! Restricting the cache preserves both forms of the weight commitment and
all recorded hash calls of the corresponding opening statement. -/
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
namespace Registry

variable {b : Registry} {role : Bool} {s : Finset Digest} {xs ys : List Frame}
def weightFrame (H : Hash) (m : Mode) (v : List Sextic) : Frame :=
  match (prepare H m v).digest with
  | none => ⟨1,Wire.fields v⟩
  | some h => ⟨13,List.ofFn h⟩

theorem weight_link (H : Hash) (m : Mode) (v : List Sextic) (state : Digest) :
    chain state (weightFrame H m v).tag (weightFrame H m v).data = absorb H state m v := by
  cases m <;> rfl

theorem retain_blocks {v : List Sextic} (cap : v.length ≤ 2^18)
    (seen : b.has (vector b.hash v)) (records : ∀ x ∈ blocks v, b.has x)
    (keep : (parts (b.hash (vector b.hash v))).keys b.cache ⊆ s) :
    vector (b.cut s).hash v = vector b.hash v ∧
    (b.cut s).hash (vector b.hash v) = b.hash (vector b.hash v) ∧
    (b.cut s).has (vector b.hash v) ∧ ∀ x ∈ blocks v, (b.cut s).has x := by
  obtain ⟨all,individual⟩ := parts_keep b v cap seen keep
  have hs (x) (h : x ∈ blocks v) := retains (records _ h) (individual _ h)
  have eq := retains seen all
  refine ⟨?_,eq.1,eq.2,fun x h => (hs x h).2⟩
  unfold vector
  rw [List.map_congr_left (f := (b.cut s).hash) (g := b.hash) (fun x h => (hs x h).1)]

theorem retain_weight {state : Digest} {v : List Sextic} {m : Mode} (cap : v.length ≤ 2^18)
    (seen : ∀ x ∈ trace b.hash state m v, b.has x)
    (bind : b.hash (absorb b.hash state m v) ∈ s)
    (keep : (extra (weightFrame b.hash m v)).keys b.cache ⊆ s) :
    weightFrame (b.cut s).hash m v = weightFrame b.hash m v ∧
    (b.cut s).hash (absorb (b.cut s).hash state m v) = b.hash (absorb b.hash state m v) ∧
    ∀ x ∈ trace (b.cut s).hash state m v, (b.cut s).has x := by
  obtain ⟨same,ok⟩ := retains (seen _ List.mem_cons_self) bind
  cases m with
  | direct =>
    refine ⟨rfl,same,?_⟩
    simpa [trace] using! ok
  | chunked =>
    have hv : b.has (vector b.hash v) := seen _ (by simp [trace])
    have hb (x) (h : x ∈ blocks v) : b.has x := seen _ (by simp [trace,h])
    have hk := has_parts (tag := 13) (d := b.hash (vector b.hash v)) (s := s) (old := b.cache) keep
    obtain ⟨eq,vec,vLive,blocksLive⟩ := retain_blocks cap hv hb hk
    have frame : weightFrame (b.cut s).hash .chunked v = weightFrame b.hash .chunked v := by
      simp [weightFrame,prepare,eq,vec]
    have step : absorb (b.cut s).hash state .chunked v = absorb b.hash state .chunked v := by
      rw [← weight_link,frame,weight_link]
    refine ⟨frame,by rw [step,same],?_⟩
    simp only [trace,step,eq]
    intro x mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ok
    rcases List.mem_cons.mp mem with rfl|mem
    · exact vLive
    exact blocksLive _ mem

theorem retain_statement (q : Statement) (seed : q.setup = b.seed role)
    (cap : q.weights.length ≤ 2^18) (log : logged b q)
    (keep : b.kept s role (q.frames b.hash)) :
    q.frames (b.cut s).hash = q.frames b.hash ∧ logged (b.cut s) q := by
  let x : Frame := ⟨0,List.ofFn q.root⟩
  let y := weightFrame b.hash q.mode q.weights
  let z : Frame := ⟨2,Wire.fields q.values⟩
  change b.kept s role [x,y,z] at keep
  have first : b.hash q.first ∈ s := by
    rw [Statement.first,seed]
    exact keep.1 [x] ⟨[y,z],rfl⟩
  have mid : b.hash (absorb b.hash (q.prior b.hash) q.mode q.weights) ∈ s := by
    rw [Statement.prior,Statement.first,seed,← weight_link]
    exact keep.1 [x,y] ⟨[z],rfl⟩
  have last : b.hash (q.last b.hash) ∈ s := by
    rw [Statement.last,Statement.state,Statement.prior,Statement.first,seed,← weight_link]
    exact keep.1 [x,y,z] ⟨[],rfl⟩
  obtain ⟨prev,one⟩ := retains (log _ (by simp [Statement.inputs])) first
  obtain ⟨frame,e,two⟩ := retain_weight cap (fun t ht => log t (by simp [Statement.inputs,ht]))
    mid (keep.2 y (by simp))
  have three := (retains (log _ (by simp [Statement.inputs])) last).2
  constructor
  · change [x,weightFrame (b.cut s).hash q.mode q.weights,z] = [x,y,z]
    rw [frame]
  · intro t ht
    unfold Statement.prior at e
    simp only [Statement.inputs,Statement.last,Statement.state,Statement.prior,prev,e,
      List.mem_cons] at ht
    rcases ht with rfl|rfl|ht
    · exact one
    · exact three
    exact two _ ht

end Registry

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
