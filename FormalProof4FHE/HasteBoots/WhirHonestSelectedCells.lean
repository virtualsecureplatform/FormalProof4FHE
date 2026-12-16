module
public import FormalProof4FHE.HasteBoots.WhirHonestSelectedEstimate

@[expose] public section
/-! Bound candidate counts directly from the two public lookup shapes. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSelectedCells
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestQueryInputs (Inputs fixed plans)
open WhirHonestQueryBounds (failure)
open WhirHonestProducerRisk (pool)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirGoldFour (K)
open WhirHonestCompletionScore (fits exactTest)
open WhirHonestFixedSampling (commands)
open WhirHonestCompletionLimit (through limit)
open WhirHonestPostRisk (profiles)
noncomputable section

open WhirLookupRegistration (Setup)
open WhirHonestPaddingCandidates (Cell candidates count)
open WhirHonestPackageSampler (left right)
open WhirHonestPointers (Plan)
open WhirHonestQueryCover (size common_size)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)

def cells (s : Setup) := s.keys.length * 2^(s.layers+1)

private theorem cube (n : ℕ) : Fintype.card (MatrixFold.Cube n) = 2^n := by
  induction n with
  | zero => change Fintype.card Unit = _; simp
  | succ n ih =>
    change Fintype.card (Bool × MatrixFold.Cube n) = _
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ,Nat.mul_comm]

theorem padding {s : Setup} {r : ℕ} (x : Plan s r) : (candidates x).card ≤ cells s := by
  refine (count x).trans ((Finset.card_le_univ _).trans ?_)
  unfold cells Cell WhirLookupLayout.Req
  rw [Fintype.card_prod,Fintype.card_fin,cube]

def bound (u : Fixed) := size u + (cells u.base.br + cells u.base.ks)

theorem recipe (u : Fixed) (x : InputPlan u) : (pool x).card ≤ bound u := by
  rw [WhirHonestGateCover.item u (fun _ : Unit => x) ()]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (common_size u)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (padding (left x)) (padding (right x)))))

variable (i : Inputs) {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields i.c.index i.c.k) (v : ℕ → K)

theorem calibrated (tries : 0 < i.c.attempts) (route : WhirHonestCheckedRoutes.test i.c = true)
    (rows : ∀ r, WhirHonestSeedRows.test (fixed i) (plans i r) = true)
    (fuel : 0 < i.c.fuel) (grind : g = 17 ∨ g = 18)
    (w0 : (l.width 0).val = 1) (w3 : (l.width 3).val = 1)
    (pass : fits i.c.fuel (commands l (fixed i)) (bound (fixed i))
      (through l (fixed i)) (limit l (fixed i) g) (profiles aux).card = true) :
    law (failure i aux l fields v) ≤ 1 / 2^128 :=
  (WhirHonestSelectedEstimate.estimate i aux l fields v tries route rows fuel grind w0 w3 _
    (fun r => recipe _ (plans i r))).trans
    ((exactTest ..).mp pass)

end
end FormalProof4FHE.HasteBoots.WhirHonestSelectedCells
