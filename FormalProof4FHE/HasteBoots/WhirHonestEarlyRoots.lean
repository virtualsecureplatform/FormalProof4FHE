module
public import FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer

@[expose] public section
/-! The gate commitment may change after registry installation. The
producer needs the other three roots and the original prelude fields. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEarlyRoots
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestLayout (Layout standalone tree)
open WhirHonestSource (blocks)
open WhirHonestParent (input before descriptors describe block_eq)
open WhirHonestPathHeader (roots earlyRoots)
open WhirHonestRound (commitments)
open WhirOodBinding (Auxiliary)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirHonestGuardedProducer (checked)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirStageReader (Spec)
noncomputable section

def Separate (l : Layout) :=
  ∀ i : Fin 4, i ≠ 3 → ∀ j < (l.width i).val, l.order i j ≠ 3

theorem single : Separate standalone := fun _ h _ _ => h

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (w : World) (c : Case) (a b d : Memory)

private theorem descriptor (idx : Fin 4)
    (h : ∀ j < (l.width idx).val, l.order idx j ≠ 3) :
    descriptors aux l w c a b d idx = describe aux l w c (before a b d) idx := by
  let r := input aux l w c a b d
  let s := before a b d
  have eq : (fun i (j : Fin (l.width idx).val) =>
      blocks aux.first.w r aux.first.half (l.order idx j.val) i) =
      (fun i (j : Fin (l.width idx).val) =>
      blocks aux.first.w s aux.first.half (l.order idx j.val) i) := by
    funext i j
    have same (u : Fin 4) (hu : u ≠ 3) : r u = s u := by
      fin_cases u <;> first | rfl | exact (hu rfl).elim
    exact congrFun (block_eq aux r s _ (same _ (h _ j.isLt))) i
  have trees : tree l w c.ctx (blocks aux.first.w r aux.first.half) idx =
      tree l w c.ctx (blocks aux.first.w s aux.first.half) idx := by
    unfold tree WhirHonestLayout.hash
    rw [eq]
  exact congrArg (fun t => WhirMultiProof.Descriptor.mk t (l.slot idx) (l.width idx)) trees

theorem stable (sep : Separate l) (i : Fin 4) (hi : i ≠ 3) :
    roots aux l w c a b d i = earlyRoots aux l w c a b d i := by
  simp only [roots,earlyRoots,commitments,descriptor aux l w c a b d i (sep i hi)]

variable {s t : Setup} {n m k i pl pk rl rr : ℕ} {bl : Spec pl rl} {dr : Spec pk rr}

theorem producer (pr : Digest) (fuel attempts : ℕ) (u : Recipe bl dr s t n m k)
    (h : Fields i k) (x y : Fin 4 → Digest) (p : Chain s n m) (r : Chain t n m)
    (same : ∀ j : Fin 4, j ≠ 3 → x j = y j) :
    checked pr fuel attempts a u h x p r = checked pr fuel attempts a u h y p r := by
  unfold checked WhirHonestProducerPair.generate WhirHonestProducerPair.br
    WhirHonestProducerPair.ks WhirHonestCommitPlan.context
  rw [same 0 (by decide),same 1 (by decide),same 2 (by decide)]

end
end FormalProof4FHE.HasteBoots.WhirHonestEarlyRoots
