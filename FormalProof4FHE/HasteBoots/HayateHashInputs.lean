module
public import FormalProof4FHE.HasteBoots.HayateDomains
public import FormalProof4FHE.HasteBoots.HayateLeaves
public import FormalProof4FHE.HasteBoots.WhirLiftCache
import all Init.Data.String.Defs

@[expose] public section
/-!
# Placement of commitment inputs in the digest domain

The input tags of the native leaf, node and binding formats
exclude them from the challenge side of the common oracle.
The statement allows arbitrary raw field words and contexts.
-/
namespace FormalProof4FHE.HasteBoots.HayateHashInputs

open NativeRootMessage (Digest)
open NativeTranscript (utf8)
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Pair Descriptor Raw node)
open WhirLiftCache (bound single group prefixBytes singleTag groupTag)
open HayateLeaves (extension column switching Sextic)
open HayateDomains (challenge)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

theorem initial {x : Input} {b : Byte} (first : x.head? = some b) (ne : b ≠ 0) :
    ¬ challenge x :=
  fun h => ne (Option.some.inj (first.symm.trans h.1))

theorem internal (height index : ℕ) (p : Pair) :
    ¬ challenge (node height index p) :=
  initial (b := 1) rfl (by decide)

variable (ctx : Digest)

theorem binding (d : Descriptor) : ¬ challenge (bound ctx d) := by
  rw [bound]
  split
  · exact initial (b := 33) rfl (by decide)
  exact initial (b := 39) rfl (by decide)

theorem switchingGroup (d : Descriptor) :
    ¬ challenge (WhirMultiProof.bound ctx d) :=
  initial (b := 35) rfl (by decide)

theorem whirParameters (suffix : Input) :
    ¬ challenge ([29] ++ utf8 "HasteBoots WHIR parameters v1" ++ suffix) :=
  initial (b := 29) rfl (by decide)

theorem liftParameters (suffix : Input) :
    ¬ challenge (utf8 "HasteBoots LiftWHIR params v1" ++ suffix) :=
  initial (b := 72) rfl (by decide)

theorem matrixParameters (suffix : Input) :
    ¬ challenge ([34] ++ utf8 "HasteBoots matrix-weighted WHIR v1" ++ suffix) :=
  initial (b := 34) rfl (by decide)

theorem profile (suffix : Input) :
    ¬ challenge (utf8 "HasteBoots classical profile v1" ++ suffix) :=
  initial (b := 72) rfl (by decide)

def stackInput (vars width : ℕ) :=
  utf8 "HasteBoots StackedVirtualPcs ctx v16" ++ List.ofFn ctx ++
    TranscriptFrame.littleEndian 8 vars ++ TranscriptFrame.littleEndian 8 width

def slotInput (i : ℕ) :=
  utf8 "HasteBoots StackedVirtualPcs slot v16" ++ List.ofFn ctx ++
    TranscriptFrame.littleEndian 8 i

theorem stacked (vars width : ℕ) : ¬ challenge (stackInput ctx vars width) :=
  initial (b := 72) rfl (by decide)

theorem slot (i : ℕ) : ¬ challenge (slotInput ctx i) :=
  initial (b := 72) rfl (by decide)

theorem slotIndex {i j : ℕ} (a : i < TranscriptFrame.lengthLimit)
    (b : j < TranscriptFrame.lengthLimit) (same : slotInput ctx i = slotInput ctx j) : i = j := by
  have h := congrArg TranscriptFrame.fromLittleEndian (List.append_cancel_left same)
  rwa [TranscriptFrame.fromLittleEndian_littleEndian _ _ a,
    TranscriptFrame.fromLittleEndian_littleEndian _ _ b] at h

theorem lifted (n i : ℕ) (v : Fin n → Raw) :
    ¬ challenge ((column ctx n).encode i v) :=
  initial (b := 76) rfl (by decide)

theorem folded (round k i : ℕ) (v : Fin (2^k) → Sextic) :
    ¬ challenge ((extension ctx round k).encode i v) :=
  initial (b := 87) rfl (by decide)

theorem plain (m n i : ℕ) (v : Fin m → Fin n → Raw) :
    ¬ challenge (WhirMultiProof.plain ctx i v) := by
  unfold WhirMultiProof.plain
  split
  · exact initial (b := 87) rfl (by decide)
  exact initial (b := 87) rfl (by decide)

theorem key (m i : ℕ) (v : Fin m → Fin 1 → Raw) :
    ¬ challenge ((switching ctx m).encode i v) := plain _ _ _ _ _

end
end FormalProof4FHE.HasteBoots.HayateHashInputs
