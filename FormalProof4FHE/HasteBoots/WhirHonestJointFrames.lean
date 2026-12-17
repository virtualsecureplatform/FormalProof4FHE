module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarScope
import all Init.Data.String.Defs

@[expose] public section
/-! All PoW nonce and coset byte queries are outside the scalar challenge domain. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointFrames
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirJointQueries (Seed Nonce powInput queryInput)
open WhirHonestScalarScope (Clear)
open TranscriptFrame (littleEndian encode sized)
noncomputable section

variable (pr : Digest)

theorem clear {x : Input} (ok : WhirHonestScalarFrame.clear x) : Clear pr x := by
  rintro tag pre head label rfl
  exact WhirHonestScalarFrame.blockedFor pr tag pre head label ok

theorem nonce (s : Seed) (n : Nonce) : Clear pr (powInput s n) := by
  apply clear
  left
  have eq : (powInput s n).head? = some 87 := by rfl
  rw [eq]
  decide

private theorem count (pre : Input) (t : ℕ) :
    (pre ++ littleEndian 8 (t * 8)).reverse[7]? ≠ some 4 := by
  rw [List.reverse_append,List.getElem?_append_left
    (by rw [List.length_reverse,TranscriptFrame.littleEndian_length]; decide)]
  change some (⟨(t * 8) % 256, Nat.mod_lt _ (by decide)⟩ : Byte) ≠ some 4
  intro eq
  have bad : t * 8 % 256 = 4 := congrArg Fin.val (Option.some.inj eq)
  omega

theorem coset (s : Seed) (n : Nonce) (t : ℕ) : Clear pr (queryInput s n t) := by
  apply clear
  right
  left
  unfold queryInput requestInput absorb
  simp only [encode,sized,← List.cons_append,← List.append_assoc]
  apply count

end
end FormalProof4FHE.HasteBoots.WhirHonestJointFrames
