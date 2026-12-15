module
public import FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection

@[expose] public section
/-! Execute the auxiliary Merkle commitment as a shared-oracle program.
The cost counts all internal hashes, including repeated inputs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRootProgram
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirHonestSiblings (Layer)
open WhirHonestTree (rise top layer root)
open WhirMultiProof (node)
noncomputable section

def hash (x : Input) : Program Digest := .hash x .pure

def up (l : ℕ) (f : ℕ → Program Digest) (i : ℕ) :=
  OracleProgram.bind (f (2*i)) fun a =>
  OracleProgram.bind (f (2*i+1)) fun b =>
  hash (node l i (a,b))

def reduce : ℕ → ℕ → (ℕ → Program Digest) → Program Digest
  | 0, _, f => f 0
  | h+1, l, f => reduce h (l+1) (up (l+1) f)

variable (w : World)

def Computes (p : Program Digest) (d : Digest) (cost : ℕ) :=
  (run p (shared w)).run.1 = d ∧ (run p (shared w)).run.2.length = cost

private theorem level (l : ℕ) (f : ℕ → Program Digest) (g : Layer) (n : ℕ)
    (ok : ∀ i, Computes w (f i) (g i) n) (i : ℕ) :
    Computes w (up l f i) (rise w l g i) (n+n+1) := by
  unfold Computes up
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,List.length_append,
    (ok _).1,(ok _).2]
  exact ⟨rfl,by rw [Nat.add_assoc]; rfl⟩

private theorem levels (h l : ℕ) (f : ℕ → Program Digest) (g : Layer) (n : ℕ)
    (ok : ∀ i, Computes w (f i) (g i) n) :
    Computes w (reduce h l f) (top w h l g) (2^h*(n+1)-1) := by
  induction h generalizing l f g n with
  | zero => simpa [reduce,top] using ok 0
  | succ h ih =>
    rw [reduce,top,show 2^(h+1)*(n+1) = 2^h*(n+n+1+1) by ring]
    exact ih _ _ _ _ (level w _ _ _ _ ok)

variable {P : Type} (encode : ℕ → P → Input) (data : ℕ → P)

def program (depth : ℕ) := reduce depth 0 (fun i => hash (encode i (data i)))

theorem computed (depth : ℕ) :
    Computes w (program encode data depth) (root w encode data depth) (2^(depth+1)-1) := by
  rw [pow_succ]
  exact levels w depth 0 _ (layer w encode data) 1 (fun _ => ⟨rfl,rfl⟩)

end
end FormalProof4FHE.HasteBoots.WhirHonestRootProgram
