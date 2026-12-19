module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuth

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuthLeaves
open WhirHonestSiblings (Shape paired parents smaller)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirNativeFractionPath (visits)
open WhirMultiProof (Entry Group group node)
open WhirProofProgram (tree level)
open WhirSharedMachine (shared)
open InputIndexedOracle (World sha512)
open NativeRootMessage (Digest)
open WhirForkExecution (next)
noncomputable section

open WhirProofProgram (hash leaves verify ensure)
open InputIndexedOracle (Input)
variable {A : Type} (w : World) (f : ℕ → A → Input) (g : ℕ → A)
    (rt : Digest) (d : ℕ) (js : List ℕ) (zs : List Digest)

def entryAt (msg : ℕ → Input) (i : ℕ) : Entry := (i,sha512 (shared w) (msg i))
local notation "Row" => (fun j => f j (g j))
local notation "Codes" => (fun i => sha512 (shared w) (f i (g i)))

theorem leafProgram :
    value (leaves f g js) w = some (js.map Codes) ∧ cost (leaves f g js) w = js.length := by
  induction js with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih =>
    have first : value (hash (f j (g j))) w = some (sha512 (shared w) (f j (g j))) := rfl
    have size : cost (hash (f j (g j))) w = 1 := rfl
    rw [leaves]
    unfold WhirForkExecution.next
    simp only [result,charge,first,size,ih.1,ih.2]
    exact ⟨rfl,by change 1 + (js.length + 0) = js.length + 1; omega⟩

theorem encoded (msg : ℕ → Input) :
    js.zip (js.map fun i => sha512 (shared w) (msg i)) = js.map (entryAt w msg) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [List.map_cons,List.zip_cons_cons,ih,entryAt]

theorem verifyTree (shape : Shape d js) :
    let packed := js.map (entryAt w Row)
    value (verify f g rt d js zs) w = value (tree rt d 0 packed zs) w ∧
      cost (verify f g rt d js zs) w = js.length + cost (tree rt d 0 packed zs) w := by
  dsimp only
  obtain ⟨out,count⟩ := leafProgram w f g js
  have pass : d ≤ 32 ∧ js ≠ [] ∧ js.length = (js.map Codes).length ∧
      js.Pairwise (· < ·) ∧ ∀ i ∈ js, i < 2^d :=
    ⟨shape.1,shape.2.1,by rw [List.length_map],shape.2.2⟩
  simp only [verify,WhirForkExecution.next,result,charge,out,count,ensure,ite_eq_left pass,
    encoded w js Row,and_self]

theorem entries (msg : ℕ → Input) :
    (js.map (entryAt w msg)).map Prod.fst = js := by
  rw [List.map_map]
  exact List.map_id _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuthLeaves
