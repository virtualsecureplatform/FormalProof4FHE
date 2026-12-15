module
public import FormalProof4FHE.HasteBoots.WhirHonestSiblings

@[expose] public section
/-! Generate the root independently of the query list and prove
acceptance by the shared-world Merkle verifier for every valid list. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestTree
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestPrepare (success ensure_iff)
open WhirProofProgram (hash leaves level tree verify)
open WhirMultiProof (node)
open WhirHonestSiblings (Layer parents siblings children entry Shape)
noncomputable section

variable {P : Type} (w : World)

def digest (x : Input) := block w x 0 64

def rise (l : ℕ) (f : Layer) : Layer :=
  fun i => digest w (node l i (children f i).2)

def top : ℕ → ℕ → Layer → Digest
  | 0, _, f => f 0
  | h+1, l, f => top h (l+1) (rise w (l+1) f)

def path : ℕ → ℕ → Layer → List ℕ → List Digest
  | 0, _, _, _ => []
  | h+1, l, f, js => siblings f js ++ path h (l+1) (rise w (l+1) f) (parents js)

theorem hashed (x : Input) : answer (hash x) w = some (digest w x) := rfl

theorem level_ok (l : ℕ) (f : Layer) (js : List ℕ) :
    answer (level l (js.map (children f))) w = some (js.map (entry (rise w l f))) := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [List.map_cons,children,level,success]
    refine ⟨_,hashed _ _,?_⟩
    rw [success]
    exact ⟨_,ih,rfl⟩

theorem tree_ok (h l : ℕ) (f : Layer) (js : List ℕ) (ok : Shape h js) :
    answer (tree (top w h l f) h l (js.map (entry f)) (path w h l f js)) w = some () := by
  induction h generalizing l f js with
  | zero =>
    rw [WhirHonestSiblings.last ok,tree,ensure_iff]
    exact ⟨⟨rfl,rfl⟩,rfl⟩
  | succ h ih =>
    rw [tree,path,WhirHonestSiblings.consume,top]
    exact (success _ _ _ _).mpr ⟨_,level_ok _ _ _ _,ih _ _ _ (WhirHonestSiblings.smaller ok)⟩

variable (encode : ℕ → P → Input) (data : ℕ → P)

def layer : Layer := fun i => digest w (encode i (data i))
def root (depth : ℕ) := top w depth 0 (layer w encode data)
def proof (depth : ℕ) (js : List ℕ) := path w depth 0 (layer w encode data) js

theorem leaves_ok (opened : ℕ → P) (js : List ℕ) (matchAt : ∀ i ∈ js, opened i = data i) :
    answer (leaves encode opened js) w = some (js.map (layer w encode data)) := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [leaves,matchAt i List.mem_cons_self,success]
    refine ⟨_,hashed _ _,?_⟩
    rw [success]
    exact ⟨_,ih (fun j hj => matchAt j (List.mem_cons_of_mem _ hj)),rfl⟩

theorem zipped (f : Layer) (js : List ℕ) : js.zip (js.map f) = js.map (entry f) := by
  induction js with
  | nil => rfl
  | cons i js ih => simp [ih,entry]

theorem verified (depth : ℕ) (js : List ℕ) (ok : Shape depth js)
    (opened : ℕ → P) (matchAt : ∀ i ∈ js, opened i = data i) :
    answer (verify encode opened (root w encode data depth) depth js
      (proof w encode data depth js)) w = some () := by
  rw [verify,success]
  refine ⟨_,leaves_ok w encode data opened js matchAt,?_⟩
  rw [ensure_iff,zipped]
  exact ⟨⟨ok.1,ok.2.1,(List.length_map ..).symm,ok.2.2⟩,tree_ok w depth 0 _ js ok⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestTree
