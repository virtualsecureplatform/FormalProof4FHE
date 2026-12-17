module
public import FormalProof4FHE.HasteBoots.WhirHonestNonceScope
public import FormalProof4FHE.HasteBoots.WhirMainChecks
import all Init.Data.String.Defs

@[expose] public section
/-! Multiproof hashes use their own domains, even for arbitrarily many columns. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkTree
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNonceScope (Separated outsideTrials blank seq)
open WhirProofProgram (ensure hash leaves level tree verify each)
open WhirForkExecution (Check)
open WhirLiftCache (Groups Block bound column)
open WhirMultiProof (Descriptor node)
noncomputable section
variable {A P : Type} {m r k : ℕ}

theorem digest (x : Input) (ok : outsideTrials x) : Separated (hash x) := by
  intro w o mem
  simp only [WhirProofProgram.hash,OracleProgram.run,ObservationReplay.run_bind,
    ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,List.append_nil,
    List.mem_singleton] at mem
  subst o
  exact ok

theorem gate {c : Prop} [Decidable c] {p : Check A} (h : Separated p) :
    Separated (ensure c p) := by
  unfold ensure
  split
  · exact h
  · exact blank _

theorem loop {f : A → Check Unit} (xs : List A) (h : ∀ x, Separated (f x)) :
    Separated (each f xs) := by
  induction xs with
  | nil => exact blank _
  | cons x xs ih => exact seq (h x) fun _ => ih

theorem nodes (l : ℕ) (gs : List WhirMultiProof.Group) : Separated (level l gs) := by
  induction gs with
  | nil => exact blank _
  | cons g gs ih =>
    obtain ⟨i,p⟩ := g
    rw [level]
    refine seq (digest _ ⟨Or.inl ?_,Or.inl ?_⟩) fun _ => seq ih fun _ => blank _
    · rw [WhirMultiProof.node_length]; decide
    · exact (by decide : some (1 : Byte) ≠ some 0)

theorem levels (root : Digest) (h l : ℕ) (xs : List WhirMultiProof.Entry) (aux : List Digest) :
    Separated (tree root h l xs aux) := by
  induction h generalizing l xs aux with
  | zero => exact gate (blank _)
  | succ h ih =>
    rw [tree]
    split
    · exact blank _
    · exact seq (nodes _ _) fun _ => ih _ _ _

theorem check (encode : ℕ → P → Input) (ok : ∀ i x, outsideTrials (encode i x))
    (opened : ℕ → P) (root : Digest) (depth : ℕ) (js : List ℕ) (aux : List Digest) :
    Separated (verify encode opened root depth js aux) := by
  have leaf : Separated (leaves encode opened js) := by
    induction js with
    | nil => exact blank _
    | cons i js ih => exact seq (digest _ (ok i _)) fun _ => seq ih fun _ => blank _
  exact seq leaf fun _ => gate (levels _ _ _ _ _)

private theorem front (x y : Input) (h : x.head? ≠ some 0) (ne : x ≠ []) :
    (x ++ y).head? ≠ some 0 := by
  cases x with
  | nil => exact (ne rfl).elim
  | cons => exact h

theorem symbol (ctx : Digest) (i : ℕ) (v : Block r k) : outsideTrials (column ctx i v) := by
  unfold column
  constructor
  · left
    simp only [List.length_append,List.length_ofFn]
    omega
  · left
    rw [List.append_assoc,List.append_assoc,List.append_assoc]
    exact front _ _ (by decide +kernel) (by decide +kernel)

theorem descriptor (ctx : Digest) (d : Descriptor) : outsideTrials (bound ctx d) := by
  unfold bound WhirLiftCache.single WhirLiftCache.group WhirLiftCache.prefixBytes
  split <;> constructor
  all_goals first
    | exact Or.inl (by simp only [List.length_append,List.length_ofFn]; omega)
    | left; simp only [List.append_assoc]; exact front _ _ (by decide +kernel) (by decide +kernel)

theorem columns (G : Groups m r) (c : WhirMainColumns.Columns G) (ctx root : Digest)
    (key : Input) : Separated (WhirMainChecks.columns G c ctx root key) := by
  unfold WhirMainChecks.columns
  refine seq (loop _ ?_) fun _ => check _ (symbol _) _ _ _ _ _
  intro i
  unfold WhirMainChecks.group
  exact seq (digest _ (descriptor _ _)) fun _ => gate (check _ (symbol _) _ _ _ _ _)

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkTree
