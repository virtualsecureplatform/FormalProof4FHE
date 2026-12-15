module
public import FormalProof4FHE.HasteBoots.WhirTerminalWire

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPreludeBranch
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Branch verify)
open WhirLookupTop (frame)
open WhirGkrTerminal (Data)
open WhirGkrLayout (Chain)
open WhirGkrLink (inputs)
open WhirForkExecution (Passed)
open WhirDeltaExecution (Built)
open WhirTerminalWire (Message session Aligned Logged)
open scoped Classical
noncomputable section

variable {s : Setup} {n m : ℕ} (d : Data s) (msg : Message d)
    (pr : Digest) (fuel attempts : ℕ) (b : Branch s)

/-- Change only the empty prefix. Every real call has a nonempty top frame. -/
def altered : Branch s :=
  { b with layers := fun xs ds =>
      if xs = [] then
        if b.layers [] ds = .pure none then .pure (some []) else .pure none
      else b.layers xs ds }

theorem unchanged : verify s pr fuel attempts (altered b) = verify s pr fuel attempts b := by
  unfold verify
  congr 1
  funext t
  congr 1
  funext ds
  have ne : ds.1 ++ frame b.top ≠ [] := by simp [frame,TranscriptFrame.encode]
  simp only [altered,ne,ite_false]

/-- For any successful aligned branch, the same program and trace can
be obtained from a branch that fails the former alignment test. -/
theorem strict {w : World} {log : List Observation} {x : Built} (c : Chain s n m)
    (h : Aligned d msg pr fuel attempts w log b x c)
    (ok : Passed w log (verify s pr fuel attempts b) x) :
    Passed w log (verify s pr fuel attempts (altered b)) x ∧
    Logged d msg pr fuel attempts w log (altered b) x c ∧
    ¬ Aligned d msg pr fuel attempts w log (altered b) x c := by
  rw [unchanged]
  refine ⟨ok,WhirTerminalWire.logged d msg pr fuel attempts w log b x c h ok,?_⟩
  intro other
  let ds := (inputs c).tables
  have eq := congrFun (congrFun (other.1.trans h.1.symm) []) ds
  by_cases original : b.layers [] ds = .pure none
  · simp [altered,original] at eq
  · simp [altered,original,Ne.symm original] at eq

end
end FormalProof4FHE.HasteBoots.WhirPreludeBranch
