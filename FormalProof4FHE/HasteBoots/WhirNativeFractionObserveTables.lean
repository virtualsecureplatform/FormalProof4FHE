module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveSide

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveTables
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open WhirNativeFractionObserveSide (Heads)
open NativeRootMessage (Digest)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeRegistry (main left tree symbols witnessRows evaluationKey flags group)
open WhirHonestNativeTables (Shape descriptor tables)
open WhirMultiProof (Descriptor)
open WhirLiftCache (bound column Block)
open WhirHonestTree (digest)

variable (t : Trusted) (x y : Ciphertext 728) (ctx : Digest)

theorem pair {n : ℕ} (d : World → Fin n → Descriptor) (h : ∀ i, Stable (fun w => d w i)) :
    Stable (fun w => ((fun i => digest w (bound ctx (d w i))),d w) : World → Heads n) :=
  Stable.both
    (vector (fun i => (h i).bind (g := fun v w => digest w (bound ctx v)) (fun _ => stream _ _ _)))
    (vector h)

theorem rotation (i : Fin 41) : Stable (fun w => group t x y w ctx i) := by
  intro w
  filter_upwards [WhirNativeFractionObserveTree.root (column ctx) (symbols (witnessRows t x y)) 19 w,
    WhirNativeFractionObserveTree.root (column ctx) (symbols (evaluationKey t)) 19 w,
    WhirNativeFractionObserveTree.root (column ctx) (symbols (flags t x y)) 19 w] with v l r h
  simp only [group,tree,l,r,h]

theorem grouped : Stable (fun w => ((main t x y w ctx).commit,(main t x y w ctx).desc)) :=
  pair ctx _ (rotation t x y ctx)

theorem registry : Stable (fun w => main t x y w ctx) :=
  (grouped t x y ctx).map (WhirNativeFractionObserveSide.tables ctx left)

theorem switched {m r : ℕ} (s : Shape m r) (d : ∀ i, ℕ → Block (s.rows i) 1) :
    Stable (fun w => ((tables s w ctx d).commit,(tables s w ctx d).desc)) := by
  refine pair ctx (fun w => descriptor s w ctx d) ?_
  intro i w
  filter_upwards [WhirNativeFractionObserveTree.root (column ctx) (d i) 19 w] with v eq
  simp only [descriptor,eq]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveTables
