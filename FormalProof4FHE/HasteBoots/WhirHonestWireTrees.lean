module
public import FormalProof4FHE.HasteBoots.WhirHonestWireKeys
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestWireTrees
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirHonestWireKeys (Clean Has Outside join append)
open WhirHonestRootProgram (hash reduce up)
open WhirMultiProof (node child)
open WhirMerkleCache (keys)
open WhirHonestLayout (Layout)
open WhirGroupSlots (Row Blocks)
open WhirOodBinding (Auxiliary)
open WhirLogSelection (Case)
open WhirOtp (Memory)
noncomputable section


variable {A B : Type} (w : World)

def Good (p : Program A) := Clean w (path p w)
def Tree (p : Program Digest) := Good w p ∧ Has w (path p w) (answer p w)

theorem concat (p : Program A) (f : A → Program B) :
    path (OracleProgram.bind p f) w = path p w ++ path (f (answer p w)) w := by
  unfold path answer
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]

theorem chain {p : Program A} {f : A → Program B}
    (a : Good w p) (b : ∀ x, Good w (f x)) : Good w (OracleProgram.bind p f) := by
  unfold Good
  rw [concat]
  exact join a (b _)

theorem blank (x : A) : Good w (.pure x) := by
  intro k mem
  cases mem

private theorem singleton (x : Input) : keys (path (hash x) w) = [x] := by
  change keys [.hash x (List.ofFn (sha512 (WhirSharedMachine.shared w) x))] = _
  simp [keys,WhirMerkleCache.keyOf]

private theorem leaf (x : Input) (outside : Outside x) (no : x.head? ≠ some 1) :
    Tree w (hash x) := by
  constructor
  · intro y mem
    rw [singleton,List.mem_singleton] at mem
    subst y
    exact ⟨outside,fun _ _ _ eq => (no (by rw [eq]; rfl)).elim⟩
  · exact ⟨x,by rw [singleton]; exact List.mem_singleton_self _,rfl⟩

private theorem pair_eq {l j m k : ℕ} {p q : WhirMultiProof.Pair}
    (eq : node l j p = node m k q) : p = q := by
  have h := (List.append_inj eq (by simp [TranscriptFrame.littleEndian_length])).2
  have vals := NativeRootMessage.payload_injective h
  simp only [List.cons.injEq] at vals
  exact Prod.ext vals.1 vals.2.1

private theorem raised (l : ℕ) (f : ℕ → Program Digest) (ok : ∀ i, Tree w (f i)) (i : ℕ) :
    Tree w (up l f i) := by
  let x := node l i (answer (f (2*i)) w,answer (f (2*i+1)) w)
  have logs : path (up l f i) w = path (f (2*i)) w ++ (path (f (2*i+1)) w ++ path (hash x) w) := by
    rw [up,concat,concat]
  constructor
  · unfold Good
    rw [logs,← List.append_assoc]
    intro y mem
    rw [append,singleton,List.mem_append,List.mem_singleton] at mem
    rcases mem with m|rfl
    · obtain ⟨out,closed⟩ := join (ok (2*i)).1 (ok (2*i+1)).1 y m
      refine ⟨out,fun a b p eq j => ?_⟩
      obtain ⟨z,hz,v⟩ := closed a b p eq j
      exact ⟨z,by rw [append]; exact List.mem_append_left _ hz,v⟩
    · refine ⟨(by decide : some (1 : Byte) ≠ some 76 ∧ some (1 : Byte) ≠ some 33 ∧ some (1 : Byte) ≠ some 39),fun a b p eq j => ?_⟩
      rw [← pair_eq eq,child]
      split
      · obtain ⟨z,hz,v⟩ := (ok (2*i)).2
        exact ⟨z,by simp only [append,List.mem_append]; exact .inl (.inl hz),v⟩
      · obtain ⟨z,hz,v⟩ := (ok (2*i+1)).2
        exact ⟨z,by simp only [append,List.mem_append]; exact .inl (.inr hz),v⟩
  · refine ⟨x,by simp only [logs,append,singleton,List.mem_append,List.mem_singleton,or_true],?_⟩
    unfold up answer
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,OracleProgram.run_bind,ObservationReplay.run_bind]
    rfl

private theorem tree (depth l : ℕ) (f : ℕ → Program Digest) (ok : ∀ i, Tree w (f i)) :
    Tree w (reduce depth l f) := by
  induction depth generalizing l f with
  | zero => exact ok 0
  | succ h ih => exact ih _ _ (raised w _ _ ok)

variable (l : Layout) (ctx : Digest) (rows : Blocks) (i : Row)

private theorem merkle : Good w (WhirHonestRootSelector.Row.merkle l ctx rows i) := by
  unfold WhirHonestRootSelector.Row.merkle WhirHonestRootProgram.program
  refine (tree w _ _ _ ?_).1
  intro j
  apply leaf
  · unfold WhirMultiProof.plain Outside
    dsimp only
    split <;> exact (by decide : (some (87 : Byte) ≠ some 76 ∧ some (87 : Byte) ≠ some 33 ∧ some (87 : Byte) ≠ some 39))
  · unfold WhirMultiProof.plain
    dsimp only
    split <;> exact (by decide : some (87 : Byte) ≠ some 1)

private theorem finish (d : Digest) : Good w (WhirHonestRootSelector.Row.finish l ctx i d) := by
  unfold WhirHonestRootSelector.Row.finish
  split
  · exact blank _ _
  · refine (leaf w _ ?_ ?_).1
    · exact (by decide : some (35 : Byte) ≠ some 76 ∧ some (35 : Byte) ≠ some 33 ∧ some (35 : Byte) ≠ some 39)
    · exact (by decide : some (35 : Byte) ≠ some 1)

private theorem selector : Good w (WhirHonestRootSelector.Row.selector l ctx rows i) :=
  chain w (merkle w l ctx rows i) (finish w l ctx i)

theorem earlyInitial (later : Digest → Blocks) :
    Good w (WhirHonestFourRoots.program l ctx rows later) := by
  unfold WhirHonestFourRoots.program WhirHonestFourRoots.collect
  apply chain w (selector _ _ _ _ _)
  intro a
  apply chain w (selector _ _ _ _ _)
  intro b
  apply chain w (selector _ _ _ _ _)
  intro c
  apply chain w (selector _ _ _ _ _)
  exact fun _ => blank _ _

private theorem one : Good w (WhirHonestDrawRoots.one l ctx rows i) := by
  unfold WhirHonestDrawRoots.one
  apply chain w (merkle _ _ _ _ _)
  intro t
  apply chain w (finish _ _ _ _ _)
  exact fun _ => blank _ _

theorem schedule {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (c : Case) (a b d : Memory) :
    Good w (WhirHonestDrawRoots.schedule l aux c a b d) := by
  unfold WhirHonestDrawRoots.schedule WhirHonestDrawRoots.collect
  apply chain w (one _ _ _ _ _)
  intro r
  apply chain w (one _ _ _ _ _)
  intro s
  apply chain w (one _ _ _ _ _)
  intro t
  apply chain w (one _ _ _ _ _)
  exact fun _ => blank _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestWireTrees
