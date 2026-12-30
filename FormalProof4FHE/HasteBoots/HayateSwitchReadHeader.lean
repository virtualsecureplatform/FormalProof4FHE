module
public import FormalProof4FHE.HasteBoots.HayateSwitchAccess

@[expose] public section
/-! Make the precomputation and transcript calls in chronological
order. In chunked mode all block digests precede the vector digest, then
both modes bind the root, the public weights and the targets. -/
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

open HayateWide (Reads)

variable {A Y : Type}

namespace Access
variable (I : Access A Y)

def prepare (w : List Sextic) : Mode → Reads A Y (Option Digest × List Bytes)
  | .direct => .done (none,[])
  | .chunked => (I.many (blocks w)).bind fun ds =>
      let x := header w.length ++ payload ds
      (I.digest x).bind fun h => .done (some h,x :: blocks w)

theorem prepare_ok (t : A → Y) (w : List Sextic) (mode : Mode) :
    (I.prepare w mode).result t =
      ((Wire.prepare (I.hash t) mode w).digest,
       match mode with
       | .direct => []
       | .chunked => vector (I.hash t) w :: blocks w) ∧
    (I.prepare w mode).cost t ≤ ((I.prepare w mode).result t).2.length := by
  cases mode with
  | direct => exact ⟨rfl,le_rfl⟩
  | chunked =>
    simp only [prepare,Reads.result_bind,Reads.cost_bind,digests,Reads.result,
      Reads.cost,Nat.add_zero,List.length_cons]
    exact ⟨rfl,Nat.add_le_add (I.many_cost _ _) (I.hash_cost _ _)⟩

def headerTree (k : Bytes) (st : Statement) : Reads A Y Cursor :=
  (I.prepare st.weights st.mode).bind fun aux =>
  (I.digest st.first).bind fun prior =>
    let mid := Prepared.absorb prior ⟨st.weights,aux.1⟩
    (I.digest mid).bind fun state =>
      let last := chain state 2 (fields st.values)
      (I.digest last).bind fun final =>
        .done ⟨final,k :: chronological (st.first :: last :: mid :: aux.2),[]⟩

def initial (H : Hash) (k : Bytes) (st : Statement) : Cursor :=
  ⟨st.start H,k :: chronological (st.inputs H),[]⟩

theorem header_eq (t : A → Y) (k : Bytes) (st : Statement) :
    (I.headerTree k st).result t = initial (I.hash t) k st := by
  simp only [headerTree,Reads.result_bind,(I.prepare_ok t st.weights st.mode).1,Reads.result]
  rfl

theorem header_cost (t : A → Y) (k : Bytes) (st : Statement) :
    (I.headerTree k st).cost t + 1 ≤ (initial (I.hash t) k st).total := by
  obtain ⟨eq,le⟩ := I.prepare_ok t st.weights st.mode
  rw [eq] at le
  simp only [headerTree,Reads.cost_bind,Reads.cost,Nat.add_zero,Cursor.total,initial,
    List.length_cons,chronological_length,Statement.inputs,trace]
  have h := I.hash_cost t
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add le
    (Nat.add_le_add (h _) (Nat.add_le_add (h _) (h _)))) 1) ?_
  cases st.mode <;> simp only [List.length_cons,List.length_nil] <;> omega

variable {r : Route p}

def start (pf : Packet r) (rest : SetupTail) (role : Bool) : Reads A Y Cursor :=
  let k := setupInput role (rest role)
  (I.digest k).bind fun seed => I.headerTree k (pf.header seed)

theorem start_ok (t : A → Y) (pf : Packet r) (rest : SetupTail) (role : Bool) :
    (I.start pf rest role).result t = pf.start (I.hash t) rest role ∧
    (I.start pf rest role).cost t ≤ (pf.start (I.hash t) rest role).total := by
  simp only [start,Reads.result_bind,Reads.cost_bind,header_eq]
  refine ⟨rfl,?_⟩
  let k := setupInput role (rest role)
  exact (Nat.add_le_add_right (I.hash_cost _ _) _).trans
    ((Nat.add_comm _ _).le.trans (I.header_cost t k (pf.header (I.hash t k))))


end Access


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
