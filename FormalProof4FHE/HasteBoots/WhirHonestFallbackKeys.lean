module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarRelease
import all Init.Data.String.Defs

@[expose] public section
/-! Separate first-pass digest selection from the second DEEP draw by input length. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFallbackKeys
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestNonceScope (Scoped chain blank)
open WhirHonestLayout (Layout)
open WhirGroupSlots (Row Blocks)
noncomputable section

abbrev Short {X : Type} (p : Program X) := Scoped (fun x => x.length ≤ 220) p

private theorem smallHash (x : Input) (h : x.length ≤ 220) :
    Short (WhirHonestRootProgram.hash x) := by
  intro w o mem
  change o ∈ [Observation.hash x (List.ofFn (sha512 w x))] at mem
  rw [List.mem_singleton] at mem
  subst o
  exact h

private theorem tree (depth l : ℕ) (f : ℕ → Program Digest) (ok : ∀ i, Short (f i)) :
    Short (WhirHonestRootProgram.reduce depth l f) := by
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
    apply smallHash
    rw [WhirMultiProof.node_length]
    decide

variable (l : Layout) (ctx : Digest) (rows : Blocks) (i : Row)

private theorem merkle : Short (WhirHonestRootSelector.Row.merkle l ctx rows i) := by
  unfold WhirHonestRootSelector.Row.merkle WhirHonestRootProgram.program
  apply tree
  intro j
  apply smallHash
  have width : (l.width i).val ≤ 4 := by
    let f : Fin (l.width i).val → Fin 4 := fun t => l.order i t.val
    have inj : Function.Injective f := by
      intro a b eq
      apply Fin.ext
      exact (l.atSlot i a.val a.isLt).symm.trans
        ((congrArg (fun r => (l.slot r).val) eq).trans (l.atSlot i b.val b.isLt))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj
  have hb : (utf8 "WHB1").length = 4 := by decide +kernel
  have hg : (utf8 "WHG1").length = 4 := by decide +kernel
  unfold WhirMultiProof.plain
  dsimp only
  split <;> simp only [WhirMultiProof.header,List.length_append,List.length_ofFn,
    TranscriptFrame.littleEndian_length, WhirMultiProof.array_len _
      (WhirMultiProof.array_len _ WhirMultiProof.raw_len),hb,hg] <;> omega

private theorem finish (d : Digest) : Short (WhirHonestRootSelector.Row.finish l ctx i d) := by
  unfold WhirHonestRootSelector.Row.finish
  split
  · exact blank _
  · apply smallHash
    rw [WhirMultiProof.bound_length]
    decide +kernel

private theorem selector : Short (WhirHonestRootSelector.Row.selector l ctx rows i) :=
  chain (merkle l ctx rows i) (finish l ctx i)

theorem initial (later : Digest → Blocks) :
    Short (WhirHonestFourRoots.program l ctx rows later) := by
  unfold WhirHonestFourRoots.program WhirHonestFourRoots.collect
  apply chain (selector _ _ _ _)
  intro a
  apply chain (selector _ _ _ _)
  intro b
  apply chain (selector _ _ _ _)
  intro c
  apply chain (selector _ _ _ _)
  exact fun _ => blank _

theorem fresh {X : Type} (p : Program X) (h : Short p) (w : World) (key : Input)
    (long : 220 < key.length) : key ∉ WhirMerkleCache.keys (WhirLifetimeSearch.path p w) := by
  intro mem
  obtain ⟨o,ho,eq⟩ := List.mem_filterMap.mp mem
  have clean := h (WhirSharedMachine.shared w) o ho
  have len : key.length ≤ 220 := by
    cases o <;> simp only [WhirMerkleCache.keyOf] at eq
    · contradiction
    all_goals split at eq <;> cases eq; exact clean
  omega

end
end FormalProof4FHE.HasteBoots.WhirHonestFallbackKeys
