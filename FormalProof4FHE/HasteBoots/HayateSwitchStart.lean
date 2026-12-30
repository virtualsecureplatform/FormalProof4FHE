module
public import FormalProof4FHE.HasteBoots.HayateSwitchExecute

@[expose] public section
/-! Reevaluate the root, prepared weight vector and targets from a recorded
hash log. Only the hash values at the actual inputs must be known. -/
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


def AtInputs (b : Registry) (H : Hash) (keys : List Bytes) :=
  ∀ x ∈ keys, b.has x ∧ b.hash x = H x

theorem weight_agrees {d : Digest} {mode : Mode} {w : List Sextic}
    (h : AtInputs b H (trace H d mode w)) :
    absorb b.hash d mode w = absorb H d mode w ∧
    trace b.hash d mode w = trace H d mode w := by
  cases mode with
  | direct => exact ⟨rfl,rfl⟩
  | chunked =>
    have vec : vector b.hash w = vector H w := by
      have eq : (blocks w).map b.hash = (blocks w).map H :=
        List.map_congr_left fun x hx => (h x (by simp [trace,hx])).2
      rw [vector,vector,eq]
    have digest := (h (vector H w) (by simp [trace])).2
    simp only [trace,absorb,prepare,Prepared.absorb,vec,digest,and_self]

theorem statement_agrees {st : Statement} (h : AtInputs b H (st.inputs H)) :
    logged b st ∧ st.start b.hash = st.start H := by
  have first : st.prior b.hash = st.prior H := (h st.first (by simp [Statement.inputs])).2
  obtain ⟨mid,history⟩ := weight_agrees (b := b) (H := H) (d := st.prior H)
    (mode := st.mode) (w := st.weights) (fun x hx => h x (by simp [Statement.inputs,hx]))
  have state : st.state b.hash = st.state H := by
    rw [Statement.state,first,mid]
    exact (h _ (by simp [Statement.inputs,trace])).2
  have last : st.last b.hash = st.last H := by rw [Statement.last,state]; rfl
  constructor
  · intro x hx
    rw [Statement.inputs,last,first,history] at hx
    exact (h x hx).1
  · rw [Statement.start,last]
    exact (h _ (by simp [Statement.inputs])).2

theorem statement_segment {st : Statement} (h : logged b st) :
    Segment b st.setup (st.frames b.hash) (st.start b.hash) := by
  have first := h st.first (by simp [Statement.inputs])
  have next := h (absorb b.hash (st.prior b.hash) st.mode st.weights)
    (by simp [Statement.inputs,trace])
  have last := h (st.last b.hash) (by simp [Statement.inputs])
  cases st with
  | mk setup root mode w v => cases mode <;> exact ⟨⟨first,next,last,trivial⟩,rfl⟩

structure Packet {p : Plan K} (r : Route p) where
  style : Metadata
  weights : p.Message
  targets : Bits p.d → K
  answers : p.Replies
  body : Body r

namespace Packet
variable {r : Route p} (pf : Packet r)

def header (seed : Digest) : Statement :=
  ⟨seed,pf.style.roots 0,pf.style.mode,(List.ofFn pf.weights).map sextic,
    (targetsOrder pf.targets).map sextic⟩

def start (H : Hash) (rest : SetupTail) (role : Bool) : Cursor :=
  let key := setupInput role (rest role)
  let st := pf.header (H key)
  ⟨st.start H,key :: st.inputs H,[]⟩

theorem begin_ok {role : Bool} (h : Backed b H names (pf.start H b.rest role)) :
    b.has (setupInput role (b.rest role)) ∧ logged b (pf.header (b.seed role)) ∧
    Segment b (b.seed role) ((pf.header (b.seed role)).frames b.hash)
      (pf.start H b.rest role).state := by
  have log : AtInputs b H (setupInput role (b.rest role) ::
      (pf.header (H (setupInput role (b.rest role)))).inputs H) := h.1
  obtain ⟨seen,eq⟩ := log (setupInput role (b.rest role)) List.mem_cons_self
  have seed : b.seed role = H (setupInput role (b.rest role)) := eq
  obtain ⟨ok,same⟩ := statement_agrees (st := pf.header (b.seed role)) (H := H)
    (b := b) (by rw [seed]; exact fun x hx => log x (List.mem_cons_of_mem _ hx))
  have st : (pf.start H b.rest role).state = (pf.header (b.seed role)).start b.hash := by
    rw [same,seed]; rfl
  rw [st]
  exact ⟨seen,ok,statement_segment (st := pf.header (b.seed role)) ok⟩

end Packet

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
