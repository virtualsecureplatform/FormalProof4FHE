module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteSerialized

@[expose] public section
/-! Obtain the opening invariants from a single polynomial encoding before the queried blocks are known. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteRows
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirStageReader (Spec Message)
open WhirLiftCache (Groups)
open WhirMainInner (Batch Readers deep corrected)
open WhirMainStages (opening)
open WhirHonestCompleteColumns (Data Bound)
open WhirHonestCompleteHead (Source raw key)
open WhirHonestCompleteMain (edge)
open WhirMultiProof (extValue baseValue)
open WhirPulled (lift)
open WhirAuxLinear (poly)
open WhirCosetEvaluation (value)
open WhirJointBatch (main)
open WhirSharedSumcheck (dot)
open WhirVeilWire (address block)
open WhirFoldTransfer (layout)
noncomputable section

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (w : World) (ctx : Digest)
    (spec : Spec p r) (msg : Message spec) (G : Groups m r) (src : Data G)
    (a : ℕ → K)

def evaluate (tail : Fin 228 → K) (z : K) :=
  value 18 a z + z ^ (2^18) * (poly tail).eval z

def encode (v : Batch) : WhirLiftBatch.Row (2^20) :=
  ⟨fun i => evaluate a v.tail (main.xs i),dot (2^18) a v.weights,
    fun i => evaluate a v.tail (v.alpha i)⟩

def combine (b : Fin (2^19)) (j : Fin 2) :=
  extValue (fun d => src.mask b.val d j) + ∑ h : Fin r,
    msg.out.fold.xs h * lift (baseValue (src.vals (G.row h).1 b.val (G.row h).2 j))

structure Encoded : Prop where
  roots : Bound G src w
  row : (opening spec msg pr).row = encode a (opening spec msg pr)
  physical : ∀ b j, combine spec msg G src b j =
    evaluate a (opening spec msg pr).tail (main.xs (layout 19 1 (b,j)))

theorem source (ok : Encoded pr w spec msg G src a) (x : WhirHonestStage.Result 1) :
    Source (edge pr grind base) w ctx pr spec msg G src a x := by
  refine ⟨ok.roots,⟨?_,?_⟩,?_,?_⟩
  · simp only [ok.row,encode]
  · intro i
    rw [deep,ok.row]
    exact (add_sub_cancel_right _ _).symm
  · intro i
    rw [corrected,ok.row]
    change evaluate a _ (main.xs i) - _ = value 18 a
      (WhirCosetEvaluation.domain (WhirMainInner.generator 20) 20 i)
    rw [WhirMainInner.domain,evaluate,add_sub_cancel_right]
  · intro i j
    rw [address,ok.row]
    exact ok.physical (block (key x) i) j

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteRows
