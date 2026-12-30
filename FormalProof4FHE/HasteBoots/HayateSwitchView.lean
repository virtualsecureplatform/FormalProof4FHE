module
public import FormalProof4FHE.HasteBoots.HayateSwitchObserved

@[expose] public section
/-! Only sampled positions of the committed word are available to the
verifier. Show that they suffice for the batch transcript, the scalar
claim and the compressed residual passed to the child stage. -/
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
open Route (withResidual)

abbrev Encoder (p : Plan K) := HayateSwitch.Encoding Goldilocks p


structure View (p : Plan K) where
  pts : p.Points
  answers : p.Replies
  rows : Fin p.d → K
  value : K
  residual : Residual Goldilocks p

namespace View

variable (v : View p)

def sparse (y : p.Col → K) : p.State :=
  ⟨v.pts,y,collapse v.rows v.answers,0,v.value⟩

def dense (word : p.Columns) : p.State :=
  p.afterFold v.pts word v.answers v.residual.finish v.rows v.value

def Matches (y : p.Col → K) (ids : p.Draws) (word : p.Columns) :=
  ∀ i ∈ picks ids, y i = collapse v.rows word i

variable {v} {y : p.Col → K} {ids : p.Draws} {word : p.Columns}

theorem Matches.values (h : v.Matches y ids word) :
    claimValues (v.sparse y) ids = claimValues (v.dense word) ids := by
  unfold claimValues
  exact congrArg (_ ++ ·) (List.map_congr_left fun i hi => h i ((mem_sort _).mp hi))

theorem Matches.frames (h : v.Matches y ids word) :
    batchFrames (v.sparse y) ids = batchFrames (v.dense word) ids := by
  simp only [batchFrames,h.values]

theorem Matches.same (h : v.Matches y ids word) :
    (withResidual (v.sparse y) v.residual).constraints ids =
      (v.dense word).constraints ids := by
  funext t
  rcases t with _|j|i
  · rfl
  · rfl
  · simp only [withResidual,sparse,dense,afterFold,State.constraints,claims,h i.val i.property]

theorem Matches.reduced (h : v.Matches y ids word) (β : p.Coeff ids) :
    (withResidual (v.sparse y) v.residual).reduced ids β = (v.dense word).reduced ids β :=
  congrArg (fun c => Eqn.batch c β) h.same

/-- The scalar term, then the out-of-domain points, then the columns in
increasing order. The verifier never expands the old residual here. -/
def batch (v : View p) (y : p.Col → K) (ids : p.Draws) (β : p.Coeff ids) :=
  let order := (picks ids).orderIsoOfFin rfl
  β none * v.value + ((∑ j, β (some (.inl j)) * (collapse v.rows v.answers j)) +
    ∑ j, β (some (.inr (order j))) * y (order j).val)

theorem Matches.batch_eq (h : v.Matches y ids word) (β : p.Coeff ids) :
    v.batch y ids β = ((v.dense word).reduced ids β).v := by
  rw [← h.reduced,← Route.value_independent]
  simp only [batch,State.reduced,State.constraints,Eqn.batch,Terms,Fintype.sum_option,
    Fintype.sum_sum_type,claims,sparse]
  exact congrArg (_ + ·) (congrArg (_ + ·)
    (((picks ids).orderIsoOfFin rfl).toEquiv.sum_comp
      (fun i => β (some (.inr i)) * y i.val)))

def advanceView {l : Layout p q} (v : View p) (enc : Encoder p) (fmt : Route.Link l)
    (y : p.Col → K) (ids : p.Draws) (β : p.Coeff ids) (z : q.Points) (r : q.Replies)
    (γ : Fin q.d → K) (value : K) : View q :=
  ⟨z,r,γ,value,(enc.update v.residual (v.sparse y) ids β).shrink fmt.size fmt.len γ⟩

theorem Matches.to_child {l : Layout p q} (h : v.Matches y ids word)
    (enc : Encoder p) (fmt : Route.Link l) (β : p.Coeff ids) (z : q.Points)
    (r : q.Replies) (γ : Fin q.d → K) (value : K) (child : q.Columns) :
    (v.advanceView enc fmt y ids β z r γ value).dense child =
      nextState l (v.dense word) child z r ids β γ value := by
  simp only [dense,advanceView,Residual.shrink_finish _ fmt.cap,Route.deferred_weight,
    h.reduced,← fmt.row,nextState]

end View

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
