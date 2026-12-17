module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkTree
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteOpen
import all Init.Data.String.Defs

@[expose] public section
/-! Exclude auxiliary and main opening authentication from the WHIR trial count. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkOpen
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNonceScope (Separated outsideTrials blank seq draw)
open WhirHonestWorkTree (gate loop check)
open WhirMultiProof (header plain Raw Quartic)
open WhirGoldFour (K)
noncomputable section

variable {n m : ℕ}

private theorem front (x y : Input) (h : x.head? ≠ some 0) (ne : x ≠ []) :
    (x ++ y).head? ≠ some 0 := by
  cases x with
  | nil => exact (ne rfl).elim
  | cons => exact h

theorem ext (ctx : Digest) (round i : ℕ) (v : Fin n → Quartic) :
    outsideTrials (WhirMultiProof.ext ctx round i v) := by
  unfold WhirMultiProof.ext header
  constructor
  · left; simp only [List.length_append,List.length_ofFn]; omega
  · left; simp only [List.append_assoc]; exact front _ _ (by decide +kernel) (by decide +kernel)

theorem row (ctx : Digest) (i : ℕ) (v : Fin m → Fin n → Raw) :
    outsideTrials (plain ctx i v) := by
  unfold plain header
  dsimp only
  split <;> constructor
  all_goals first
    | exact Or.inl (by simp only [List.length_append,List.length_ofFn]; omega)
    | left; simp only [List.append_assoc]; exact front _ _ (by decide +kernel) (by decide +kernel)

theorem auth (ctx root : Digest) (round depth : ℕ) (js : List ℕ)
    (op : WhirProofRounds.Opening n) :
    Separated (WhirProofRounds.authenticate ctx root round depth js op) :=
  gate (check _ (ext _ _) _ _ _ _ _)

theorem base (d : WhirGroupSlots.Info) (c : WhirCacheAgreement.Commitments)
    (root : Digest) (table : WhirGroupSlots.Table) (js : List ℕ) (b : WhirProofProgram.Base) :
    Separated (WhirProofProgram.base d c root table js b) := by
  unfold WhirProofProgram.base
  exact gate (seq (loop _ fun _ => check _ (row _) _ _ _ _ _) fun _ =>
    gate (check _ (row _) _ _ _ _ _))

theorem series (pr : Digest) (r fuel h : ℕ) (msg : Fin h → WhirPublicRounds.Poly)
    (i : ℕ) (pre : Input) (sigma : K) :
    Separated (WhirProofLoop.execute pr r fuel h msg i pre sigma) := by
  induction h generalizing i pre sigma with
  | zero => exact blank _
  | succ n ih =>
    rw [WhirProofLoop.execute]
    exact gate (seq (draw _ _ _ _) fun _ => seq (ih _ _ _ _) fun _ => blank _)

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkOpen
