module
public import FormalProof4FHE.HasteBoots.HayateSwitchAgain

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

variable {G : Hash}

theorem EqualOn.weight {state : Digest} {w : List Sextic} {mode : Mode}
    (same : EqualOn H G (trace H state mode w)) :
    absorb G state mode w = absorb H state mode w ∧
    trace G state mode w = trace H state mode w := by
  cases mode with
  | direct => exact ⟨rfl,rfl⟩
  | chunked =>
    have vec : vector G w = vector H w := by
      have eq : (blocks w).map G = (blocks w).map H :=
        List.map_congr_left fun x hx => same x (by simp [trace,hx])
      rw [vector,vector,eq]
    have digest := same (vector H w) (by simp [trace])
    simp only [trace,absorb,prepare,Prepared.absorb,vec,digest,and_self]

theorem EqualOn.header {st : Statement} (same : EqualOn H G (st.inputs H)) :
    st.start G = st.start H ∧ st.inputs G = st.inputs H := by
  have first : st.prior G = st.prior H := same st.first (by simp [Statement.inputs])
  obtain ⟨mid,history⟩ := EqualOn.weight (G := G) (H := H) (state := st.prior H)
    (mode := st.mode) (w := st.weights) (fun x hx => same x (by simp [Statement.inputs,hx]))
  have state : st.state G = st.state H := by
    rw [Statement.state,first,mid]
    exact same _ (by simp [Statement.inputs,trace])
  have last : st.last G = st.last H := by rw [Statement.last,state]; rfl
  constructor
  · rw [Statement.start,last]
    exact same _ (by simp [Statement.inputs])
  · rw [Statement.inputs,last,first,history]; rfl

theorem statement_agrees {st : Statement} (h : AtInputs b H (st.inputs H)) :
    logged b st ∧ st.start b.hash = st.start H := by
  have same : EqualOn H b.hash (st.inputs H) := fun x hx => (h x hx).2
  obtain ⟨eq,keys⟩ := same.header
  exact ⟨fun x hx => (h x (keys ▸ hx)).1,eq⟩

theorem statement_segment {st : Statement} (h : logged b st) :
    Segment b st.setup (st.frames b.hash) (st.start b.hash) := by
  have first := h st.first (by simp [Statement.inputs])
  have next := h (absorb b.hash (st.prior b.hash) st.mode st.weights)
    (by simp [Statement.inputs,trace])
  have last := h (st.last b.hash) (by simp [Statement.inputs])
  cases st with
  | mk setup root mode w v => cases mode <;> exact ⟨⟨first,next,last,trivial⟩,rfl⟩

/-- Record the weight preparation by block number, followed by the vector
digest. The three actual chain calls bind root, weight and targets. -/
def chronological : List Bytes → List Bytes
  | root :: last :: mid :: extra =>
    (match extra with
    | [] => []
    | vector :: xs => xs ++ [vector]) ++ [root,mid,last]
  | xs => xs

theorem chronological_perm (xs : List Bytes) : (chronological xs).Perm xs := by
  match xs with
  | root :: last :: mid :: extra =>
    have begin : (match extra with
      | [] => []
      | vector :: xs => xs ++ [vector]).Perm extra := by
      cases extra with
      | nil => exact List.Perm.refl _
      | cons v xs => exact List.perm_append_comm (l₁ := xs) (l₂ := [v])
    exact (begin.append (List.Perm.refl [root,mid,last])).trans
      (List.perm_append_comm.trans (List.Perm.cons root (List.Perm.swap last mid extra)))
  | [] | [_] | [_,_] => exact List.Perm.refl _

theorem chronological_length (xs : List Bytes) : (chronological xs).length = xs.length :=
  (chronological_perm xs).length_eq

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
  ⟨st.start H,key :: chronological (st.inputs H),[]⟩

theorem begin_ok {role : Bool} (h : Backed b H names (pf.start H b.rest role)) :
    b.has (setupInput role (b.rest role)) ∧ logged b (pf.header (b.seed role)) ∧
    Segment b (b.seed role) ((pf.header (b.seed role)).frames b.hash)
      (pf.start H b.rest role).state := by
  have log : AtInputs b H (setupInput role (b.rest role) ::
      (pf.header (H (setupInput role (b.rest role)))).inputs H) :=
    fun x hx => h.1 x (((chronological_perm _).cons _).mem_iff.mpr hx)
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
