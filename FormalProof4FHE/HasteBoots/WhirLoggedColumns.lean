module
public import FormalProof4FHE.HasteBoots.WhirMainWire

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLoggedColumns
open InputIndexedOracle NativeTranscript ObservationReplay
open NativeRootMessage (Digest)
open WhirMultiProof (Cache resolve frozen node word)
open WhirLiftCache (Groups words Group descriptor bound blockAt column Block)
open WhirSharedMachine (shared view history seen)
open WhirMerkleCache (cache keys mem_keys)
open WhirPreludeCases (tape filled)
open WhirMainColumns (mask)
open TranscriptFrame (littleEndian)
open scoped Classical
noncomputable section

/-- Only these four encodings enter the two column readers. -/
def relevant (x : Input) :=
  (x.length = 134 ∧ [1] <+: x) ∨ utf8 "LWH1" <+: x ∨
  littleEndian 8 WhirLiftCache.singleTag.length ++ WhirLiftCache.singleTag <+: x ∨
  littleEndian 8 WhirLiftCache.groupTag.length ++ WhirLiftCache.groupTag <+: x

def Complete (obs : List Observation) :=
  ∀ x ∈ keys obs, relevant x → ∃ bs, Observation.output x 0 bs ∈ obs.map view ∧ bs.length = 64

def logged (obs : List Observation) : Cache := fun x =>
  if x ∈ keys obs then some (block (tape obs) x 0 64) else none

def Agree (old final : Cache) := ∀ x, relevant x → old x = final x

theorem read {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) (w : World) (all : Complete (history step q start w).2) :
    Agree (logged (history step q start w).2) (cache step start q w) := by
  intro x rel
  unfold logged cache seen
  simp only [← mem_keys]
  split_ifs with h
  · obtain ⟨bs,mem,len⟩ := all x h rel
    have truth := WhirMerkleCache.truthful_view step start q w
    have copy := agrees_of_same _ _ _ truth (filled truth)
    have a := truth _ mem
    have b := copy _ mem
    simp only [Matches,len,bytes] at a b
    exact congrArg some (List.ofFn_injective (b.trans a.symm))
  · rfl

variable {old final : Cache} (same : Agree old final)
include same

theorem resolve_eq {P : Type} (enc : P → Input) (fallback : P) (d : Digest)
    (ok : ∀ p, relevant (enc p)) :
    resolve old enc fallback d = resolve final enc fallback d := by
  have eq (p) := same _ (ok p)
  simp only [resolve,eq]

theorem path (root : Digest) (depth h i : ℕ) :
    frozen old root depth h i = frozen final root depth h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    rw [frozen,frozen,ih,resolve_eq same]
    intro p
    exact .inl ⟨WhirMultiProof.node_length _ _ _,by simp [node,List.IsPrefix]⟩

theorem leaf {r k : ℕ} (ctx root : Digest) (depth i : ℕ) :
    word (column (r := r) (k := k) ctx) 0 old root depth i = word (column ctx) 0 final root depth i := by
  rw [word,word,path same,resolve_eq same]
  intro p
  exact .inr (.inl (by simp [column,List.IsPrefix,List.append_assoc]))

theorem tree (a : Group) : descriptor a old = descriptor a final := by
  apply resolve_eq same
  intro d
  unfold bound
  split
  · exact .inr (.inr (.inl (by simp [WhirLiftCache.single,WhirLiftCache.prefixBytes,List.IsPrefix,List.append_assoc])))
  · exact .inr (.inr (.inr (by simp [WhirLiftCache.group,WhirLiftCache.prefixBytes,List.IsPrefix,List.append_assoc])))

theorem rows {n r : ℕ} (G : Groups n r) (b k : ℕ) : words G b k old = words G b k final := by
  funext i j
  simp only [words,blockAt,tree same,leaf same]

theorem masks (ctx root : Digest) : mask old ctx root = mask final ctx root := by
  funext i
  simp only [mask,leaf same]

end
end FormalProof4FHE.HasteBoots.WhirLoggedColumns
