module
public import FormalProof4FHE.HasteBoots.WhirHonestNonceScope
public import FormalProof4FHE.HasteBoots.WhirHonestDrawRoots
import all Init.Data.String.Defs

@[expose] public section
/-! The nonce domain is separate from leaves, internal nodes and bound roots,
including when the first digest selects all remaining leaf data. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNonceRoots
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestNonceScope (Early Guarded forget chain blank)
open WhirHonestLayout (Layout)
open WhirGroupSlots (Row Blocks)
open WhirOodBinding (Auxiliary)
open WhirLogSelection (Case)
open WhirOtp (Memory)
noncomputable section

private theorem longHash (x : Input) (h : 51 < x.length)
    (front : x.head? ≠ some 0) :
    Early (WhirHonestRootProgram.hash x) := by
  intro w o mem
  change o ∈ [Observation.hash x (List.ofFn (sha512 w x))] at mem
  rw [List.mem_singleton] at mem
  subst o
  exact ⟨⟨⟨Or.inl h,Or.inl front⟩,Or.inl front⟩,Or.inl front⟩

private theorem tree (depth l : ℕ) (f : ℕ → Program Digest) (ok : ∀ i, Early (f i)) :
    Early (WhirHonestRootProgram.reduce depth l f) := by
  induction depth generalizing l f with
  | zero => exact ok 0
  | succ h ih =>
    rw [WhirHonestRootProgram.reduce]
    apply ih
    intro i
    unfold WhirHonestRootProgram.up
    apply chain (ok _)
    intro a
    apply chain (ok _)
    intro b
    apply longHash
    rw [WhirMultiProof.node_length]
    decide
    exact (by decide : some (1 : Byte) ≠ some 0)

variable (l : Layout) (ctx : Digest) (rows : Blocks) (i : Row)

private theorem merkle : Early (WhirHonestRootSelector.Row.merkle l ctx rows i) := by
  unfold WhirHonestRootSelector.Row.merkle WhirHonestRootProgram.program
  apply tree
  intro j
  apply longHash
  · unfold WhirMultiProof.plain
    dsimp only
    split <;> simp only [WhirMultiProof.header,List.length_append,List.length_ofFn] <;> omega
  · unfold WhirMultiProof.plain
    dsimp only
    split <;> exact (by decide : some (87 : Byte) ≠ some 0)

private theorem finish (d : Digest) : Early (WhirHonestRootSelector.Row.finish l ctx i d) := by
  unfold WhirHonestRootSelector.Row.finish
  split
  · exact blank _
  · apply longHash
    rw [WhirMultiProof.bound_length]
    omega
    exact (by decide : some (35 : Byte) ≠ some 0)

private theorem selector : Early (WhirHonestRootSelector.Row.selector l ctx rows i) :=
  chain (merkle l ctx rows i) (finish l ctx i)

theorem earlyInitial (later : Digest → Blocks) :
    Early (WhirHonestFourRoots.program l ctx rows later) := by
  unfold WhirHonestFourRoots.program WhirHonestFourRoots.collect
  apply chain (selector _ _ _ _)
  intro a
  apply chain (selector _ _ _ _)
  intro b
  apply chain (selector _ _ _ _)
  intro c
  apply chain (selector _ _ _ _)
  exact fun _ => blank _

theorem initial (later : Digest → Blocks) :
    Guarded (WhirHonestFourRoots.program l ctx rows later) :=
  forget (earlyInitial l ctx rows later)

private theorem one : Early (WhirHonestDrawRoots.one l ctx rows i) := by
  unfold WhirHonestDrawRoots.one
  apply chain (merkle _ _ _ _)
  intro t
  apply chain (finish _ _ _ _)
  exact fun _ => blank _

theorem schedule {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (c : Case) (a b d : Memory) :
    Guarded (WhirHonestDrawRoots.schedule l aux c a b d) := by
  apply forget
  unfold WhirHonestDrawRoots.schedule WhirHonestDrawRoots.collect
  apply chain (one _ _ _ _)
  intro r
  apply chain (one _ _ _ _)
  intro s
  apply chain (one _ _ _ _)
  intro t
  apply chain (one _ _ _ _)
  exact fun _ => blank _

end
end FormalProof4FHE.HasteBoots.WhirHonestNonceRoots
