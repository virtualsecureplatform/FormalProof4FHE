module
public import FormalProof4FHE.HasteBoots.HayateProofBook

@[expose] public section
/-!
# Start the private record after preprocessing

Each oracle call is still made. Before the boundary only the
ordinary verifier state is updated. This works even if some
preprocessing steps request no bytes.
-/
namespace FormalProof4FHE.HasteBoots.HayateSuffixCapture

open InputIndexedOracle (World)
open HayateXofReader (Verifier run)
open HayateArchive (State save book boot)
open HayateProofBook (Part Quiet)
open HayateByteDomain (D X)
open HayateLong (Circuit)
open HayateClean (Work)
open HayateFull (probability loss)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

variable {m : ℕ} {S : Type} (v : Verifier m S) (cut : ℕ)

def record : Verifier m (State m S) where
  ask j x := v.ask j x.1
  advance j x t := (v.advance j x.1 t,
    if j < cut then x.2 else x.2 ++ save (v.ask j x.1) t)

variable (w : World) (s : S) (j : ℕ)

def result := run (record v cut) w (s,[]) j

theorem state : (result v cut w s j).1 = run v w s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [result,run,run,← ih]
    rfl

theorem empty (before : j ≤ cut) : (result v cut w s j).2 = [] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [result,run]
    simp only [record,ite_eq_left (show j < cut from before)]
    exact ih (by omega)

theorem split : book v w s (cut+j) =
    book v w s cut ++ (result v cut w s (cut+j)).2 := by
  induction j with
  | zero => rw [Nat.add_zero,empty _ _ _ _ _ le_rfl,List.append_nil]
  | succ j ih =>
    rw [Nat.add_succ,HayateArchive.next,ih,List.append_assoc,← state v cut w s]
    unfold result
    rw [run]
    simp only [record,ite_eq_right (show ¬ cut+j < cut by omega)]

theorem keep (quiet : Quiet (book v w s cut)) :
    Part (result v cut w s (cut+j)).2 (book v w s (cut+j)) :=
  HayateProofBook.keep _ _ _ _ (split v cut w s j) quiet

def trim (cut : ℕ) (x : State m S) : State m S := (x.1,x.2.drop cut)

theorem erase (all : (book v w s cut).length = cut) :
    result v cut w s (cut+j) = trim cut (HayateArchive.result v w s (cut+j)) := by
  apply Prod.ext
  · exact (state ..).trans (HayateArchive.value ..).symm
  change _ = (book v w s (cut+j)).drop cut
  rw [split]
  conv => rhs; arg 1; rw [← all]
  rw [List.drop_left]

variable {l : ℕ} {B C : Type} [Fintype B] [DecidableEq B] (p : Circuit m l B) (q : ℕ)
    (init : Work (D m) (X m) B → S) (a : State m S → Prop) (claim : S → C) (bad : C → Prop)

theorem mass (all : ∀ world input, (book v world (init input) cut).length = cut) :
    probability (record v cut) (cut+j) p q (boot init) a (claim ∘ Prod.fst) bad =
      probability (HayateArchive.capture v) (cut+j) p q (boot init)
        (a ∘ trim cut) (claim ∘ Prod.fst) bad := by
  unfold probability
  have eq : loss (record v cut) (cut+j) (boot init) a (claim ∘ Prod.fst) bad =
      loss (HayateArchive.capture v) (cut+j) (boot init)
        (a ∘ trim cut) (claim ∘ Prod.fst) bad := by
    funext world input
    unfold loss
    have equal := erase v cut world _ j (all world input)
    unfold result HayateArchive.result at equal
    simp only [boot,equal]
    rfl
  rw [eq]

end
end FormalProof4FHE.HasteBoots.HayateSuffixCapture
