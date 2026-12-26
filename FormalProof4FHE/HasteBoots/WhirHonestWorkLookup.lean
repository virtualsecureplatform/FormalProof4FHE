module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkResponse

@[expose] public section
/-! The checked lookup branches and stage receipts expose no framed WHIR trials. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkLookup
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNonceScope (Separated draw seq blank trials child)
open WhirLookupRegistration (Setup Prelude Start Packet branch verify)
open WhirGkrExecution (Wires layer run execute)
open WhirGkrLayout (Index)
open WhirHonestCommitPlan (write)
open WhirStageReader (Spec)
open WhirHonestPackageSampler (Recipe)
noncomputable section

variable {s t : Setup} {n m k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel attempts : ℕ)

theorem layers (wire : Wires s) (js : List (Index s)) (pre : Input) :
    Separated (run pr fuel wire js pre) := by
  induction js generalizing pre with
  | nil => exact blank _
  | cons j js ih =>
    rw [run]
    apply seq
    · unfold layer
      exact seq (draw _ _ _ _) fun _ => seq (WhirHonestWorkResponse.series _ _ _ _ _ _ _)
        fun _ => seq (draw _ _ _ _) fun _ => blank _
    intro
    exact seq (ih _) fun _ => blank _

theorem segment (wire : Wires s) (suffix : Input) (pre : Input)
    (ds : WhirLookupRegistration.Draws s) :
    Separated (WhirGkrLink.segment pr fuel ⟨wire,fun _ _ _ => .pure (some suffix)⟩ pre ds) := by
  unfold WhirGkrLink.segment execute
  refine seq ?_ fun _ => seq (blank _) fun _ => blank _
  exact seq (draw _ _ _ _) fun _ => seq (draw _ _ _ _) fun _ =>
    seq (layers _ _ _ _ _) fun _ => blank _

def Clean (p : Packet s) := ∀ pre ds, Separated (p.layers pre ds)

theorem lookup (st : Start i) (p : Packet s) (ok : Clean p) :
    Separated (verify s pr fuel attempts (branch s st p)) := by
  unfold verify
  exact seq (trials (child _ _)) fun _ =>
    seq (trials (WhirHonestNonceSampler.tables _ _ _ _ _ _)) fun _ =>
    seq (ok _ _) fun _ => seq (draw _ _ _ _) fun _ => seq (blank _) fun _ => blank _

def Written (mode : Prelude s t i k) :=
  ∃ (st : Start i) (a : Packet s) (b : Packet t), Clean a ∧ Clean b ∧
    mode.initial = .pure (some (st,a)) ∧
    (∀ x, mode.second st a x = .pure (some b)) ∧
    ∀ x y, Separated (mode.finish st a x b y)

theorem writer (a : WhirOtp.Memory) (u : Recipe l z s t n m k)
    (h : WhirHonestCommitPlan.Fields i k) (v : Fin 4 → Digest) :
    Written (write pr fuel a u h v) := by
  refine ⟨WhirHonestCommitPlan.start h v,WhirHonestCommitPlan.first pr fuel a u h v,
    WhirHonestCommitPlan.second pr fuel a u h v,?_,?_,rfl,fun _ => rfl,fun _ _ => blank _⟩
  all_goals
    intro pre ds
    exact segment _ _ _ _ _ _

theorem coeff (r : ℕ) (pre : Input) :
    Separated (WhirStageExecution.coefficients pr fuel r pre) := by
  induction r generalizing pre with
  | zero => exact blank _
  | succ r ih =>
    rw [WhirStageExecution.coefficients]
    exact seq (draw _ _ _ _) fun _ => seq (ih _) fun _ => blank _

theorem replay (cfg : Spec pl rl) (msg : WhirStageReader.Message cfg) :
    Separated (WhirHonestStageSampler.replay cfg pr fuel msg) := by
  unfold WhirHonestStageSampler.replay WhirStageExecution.run
  exact seq (draw _ _ _ _) fun _ => seq (draw _ _ _ _) fun _ =>
    seq (coeff _ _ _ _) fun _ => seq (draw _ _ _ _) fun _ => seq (draw _ _ _ _) fun _ => blank _

theorem receipts (c : WhirLogSelection.Case) (a : WhirAuxFork.Parent) :
    Separated (WhirHonestParentChecked.receipts c a) :=
  seq (replay _ _ _ _) fun _ => seq (replay _ _ _ _) fun _ => blank _

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkLookup
