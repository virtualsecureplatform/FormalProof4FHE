module
public import FormalProof4FHE.HasteBoots.HayateBatchScript
public import FormalProof4FHE.HasteBoots.HayateOpeningScript
public import FormalProof4FHE.HasteBoots.HayateVerifier

@[expose] public section
/-!
# From a sparse request matrix to a single opening

Only a terminal equality and the opening verifier are used for
acceptance. The conclusion is simultaneous validity of all sparse
requests on a single tuple from the original received-word list.
-/
namespace FormalProof4FHE.HasteBoots.HayateStage

open HayateGoldSix (K)
open HayateBundles HayateChecks HayateScript HayateFront
open HayateOpeningScript HayateBatchScript HayateVerifier
open HayateSparse (Trace)
open HayateOpening (weights)
open HayateWhirScript (Proof)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

structure Stage (d r : ℕ) (bs : List Bool) where
  length : ℕ
  code : Code length d
  ys : Matrix length r
  stages : ℕ
  terms : ℕ
  queries : ℕ
  width : ℕ
  batch : Batch d stages terms r queries width
  opening : Opening code ys bs

def calls (d : ℕ) (bs : List Bool) := bill d ++ bs

namespace Stage
variable {d r : ℕ} {bs : List Bool} (p : Stage d r bs)

def valid := ∃ u ∈ p.code.list p.ys,
  ∀ i j, p.batch.req.claims i j = p.batch.req.values (Trace.rows (d := d) u) d i j

def verify : Script Prop (calls d bs) :=
  (p.batch.program p.code p.ys).bind fun t =>
    (p.opening.program (weights t.finalState.xs) t.opened).map fun ok =>
      t.finalState.check ∧ ok

theorem recover {log : Log} {ok : Prop} (safe : Safe log)
    (run : Runs log p.verify ok) (accept : ok) : p.valid := by
  unfold verify at run
  obtain ⟨t,hr,more⟩ := Runs.bind run
  obtain ⟨pass,hp,rfl⟩ := Runs.map more
  obtain ⟨eq,_,_,receipt⟩ := p.batch.recorded _ _ hr
  obtain ⟨u,h,opened⟩ := p.opening.recover _ _ safe hp accept.2
  have all := t.recover p.code p.ys safe ⟨receipt,accept.1⟩ h opened
  unfold Trace.valid at all
  rw [eq] at all
  exact ⟨u,h,all⟩

end Stage

abbrev mainBill (r : ℕ) := liftedBill r mainTail
abbrev keyBill := plainBill keyTail

abbrev Main (r : ℕ) := Stage 18 r (mainBill r)
abbrev Key (g : ℕ) := Stage 11 (26*g+13) keyBill

variable {r s m g q w : ℕ} (prof : Protocol16BlowupProfile)

def main (ys : Matrix (HayatePcs.mainSize prof) r) (b : Batch 18 s m r q w)
    (replies : Replies r) (y : K) (rest : Proof 18 mainTail) : Main r :=
  ⟨_, HayatePcs.mainCode prof,ys,s,m,q,w,b,
    lifted (HayatePcs.params prof) ys replies (HayateFront.main prof y rest)⟩

def key (small : g ≤ 1024) (ys : Matrix (HayateKey.size prof) (26*g+13))
    (b : Batch 11 s m (26*g+13) q w) (y : K) (rest : Proof 11 keyTail) : Key g :=
  ⟨_, HayateKey.code prof,ys,s,m,q,w,b,plain prof small ys (HayateFront.key prof y rest)⟩

/-- The count covers the two PCS verifiers only. The GKR, atomic
    and shared-key challenges precede the corresponding openings. -/
theorem counts (r : ℕ) :
    (calls 18 (mainBill r)).length = r + 46 ∧
    (calls 18 (mainBill r)).count true = 5 ∧
    (calls 11 keyBill).length = 26 ∧ (calls 11 keyBill).count true = 5 := by
  simp [calls,mainBill,keyBill,liftedBill,plainBill,HayateRowScript.bill,bill,
    List.count_replicate,mainTail,keyTail,HayateWhirScript.bill,HayateWhirScript.finalBill]

theorem fit (r : ℕ) (size : r ≤ 138*1024+192) :
    Fits (calls 18 (mainBill r)) ∧ Fits (calls 11 keyBill) := by
  obtain ⟨m,w,k,u⟩ := counts r
  unfold Fits
  omega

end
end FormalProof4FHE.HasteBoots.HayateStage
