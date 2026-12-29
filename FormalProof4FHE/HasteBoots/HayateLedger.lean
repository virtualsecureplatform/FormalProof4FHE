module
public import FormalProof4FHE.HasteBoots.HayateFlowLinks
public import FormalProof4FHE.HasteBoots.HayateActual

@[expose] public section
/-!
# From the list of native operations to the ordered-history condition

The two projections used in the quantum reduction now come
from the same verifier input list. In particular no hypothesis
about the hash database is imposed on an implementation of
an individual fork, finish, checkpoint or receipt.
-/
namespace FormalProof4FHE.HasteBoots.HayateLedger

open InputIndexedOracle (World Input)
open HayateCallList (asked Logged effective yes no)
open HayateFlow (Walk Cursor identity)
open HayateFlowState (Valid)
open HayateXofReader (Verifier old)
open HayateByteDomain (D X left)
open HayateClean (Work)
open HayateActual (Case Ordered)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000

variable {w : World} {l : List Input} {c : Cursor} {db : Cache}

theorem valid (h : Walk w l c) (free : ¬ Collision db) (logged : Logged w db l) :
    Valid db (effective l) c := by
  induction h with
  | begin app p fit main => exact HayateFlowState.init app p fit main
  | hash _ x other ih =>
    rw [no _ other]
    exact ih logged.prior
  | append _ a v fit len ih => exact (ih logged).append a v fit len
  | bytes _ a n fit len regular ih =>
    have u := ih logged.prior
    rw [yes _ ((HayateDomains.bytes u.input fit n).mpr regular)]
    exact u.bytes free w a n fit len regular
  | @field xs p _ a n r fit _ typed ans ih =>
    have u := ih logged.prior
    have tag := HayateDomains.field u.input fit HayateCollector.prime n
    have eq : effective (xs ++ [HayateFieldRequest.address p.current a n, HayateFlow.receipt r]) =
        if a = identity then effective xs else effective xs ++ [HayateFieldRequest.address p.current a n] := by
      have nr : ¬ HayateDomains.challenge (HayateFlow.receipt r) :=
        HayateDomains.receipt r.phase.consumed
      rw [← List.singleton_append,← List.append_assoc,no _ nr]
      by_cases e : a = identity
      · rw [ite_eq_left e]
        exact no _ (mt tag.mp (fun f => f e))
      rw [ite_eq_right e]
      exact yes _ (tag.mpr e)
    rw [eq]
    exact u.field free w a n r fit typed ans
  | fork _ a v fit len root space ih =>
    have u := ih logged.prior
    have seed := HayateDomains.seed u.input fit len
    rw [no _ seed]
    exact HayateFlowLinks.fork u w a v fit len root space (logged _ (by simp) seed)
  | finish _ p a active ih =>
    have u := ih logged.prior
    have final := HayateDomains.finish u.input
    rw [no _ final]
    exact HayateFlowLinks.finish u w p a active (logged _ (by simp) final)

variable {m : ℕ} {S B : Type} (v : Verifier m S) (world : World) (s : S) (steps : ℕ)

theorem chronological (trace : Walk world (asked v world s steps) c)
    (free : ¬ Collision (old v world s steps)) :
    let names := HayateCalls.tape v world s steps
    names.length = c.draws ∧ HayateChronology.Seen (old v world s steps) (names.map (left m)) := by
  have ok := valid trace free (HayateCallList.logged _ _ _ _)
  rw [← HayateCallList.names] at ok
  exact ⟨by simpa using ok.count.symm,ok.seen⟩

variable (a b : List Bool) (init : Work (D m) (X m) B → S) (verify : S → Prop)

def Follows := ∀ p : Case a b v steps init verify, ∃ z,
  Walk p.world (asked v p.world (init p.z) steps) z ∧ z.draws = a.length + b.length

theorem ordered (h : Follows v steps a b init verify) : Ordered a b v steps init verify := by
  intro p
  obtain ⟨z,walk,count⟩ := h p
  have ok := chronological _ _ _ _ walk p.free
  exact ⟨ok.1.trans count,ok.2⟩

end
end FormalProof4FHE.HasteBoots.HayateLedger
