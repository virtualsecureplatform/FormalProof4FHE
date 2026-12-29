module
public import FormalProof4FHE.HasteBoots.HayateHashDriver

@[expose] public section
/-!
# All-column authentication from the root computation

A complete level pairs every two adjacent indices. The auxiliary
path is empty. Induction on the depth uses only the hash calls
made by the existing bottom-up root program.
-/
namespace FormalProof4FHE.HasteBoots.HayateTreeRun

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestSiblings (Layer entry children)
open WhirHonestRootProgram (up reduce)
open WhirMultiProof (Cache group parents run node)
open HayateHashProgram (value Loaded bind_value bind_loaded loaded_hash)
open HayateDigestLog (logged)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000

theorem pairs (f : Layer) (n start : ℕ) :
    group ((List.range' (2*start) (2*n)).map (entry f)) [] =
      some ((List.range' start n).map (children f),[]) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,List.range'_succ,List.range'_succ,List.range'_succ]
    simp only [List.map_cons,group,entry,children]
    rw [show 2*start+1+1 = 2*(start+1) by omega,ih]
    simp

theorem paired (f : Layer) (h : ℕ) :
    group ((List.range (2^(h+1))).map (entry f)) [] =
      some ((List.range (2^h)).map (children f),[]) := by
  rw [pow_succ',List.range_eq_range',List.range_eq_range']
  exact pairs f _ 0

variable (w : World) (db : Cache) (l : ℕ) (f : ℕ → Program Digest)

def labels : Layer := fun i => value w (f i)

theorem level (i : ℕ) :
    Loaded w (up l f i) (logged db) ↔
      Loaded w (f (2*i)) (logged db) ∧ Loaded w (f (2*i+1)) (logged db) ∧
        db (node l i (children (labels w f) i).2) = some (labels w (up l f) i) := by
  unfold up
  rw [bind_loaded,bind_loaded,loaded_hash]
  unfold labels
  rw [bind_value,bind_value,HayateHashProgram.hash_value]
  rfl

theorem ascend (js : List ℕ)
    (h : ∀ i ∈ js, Loaded w (up l f i) (logged db)) :
    parents db l (js.map (children (labels w f))) =
      some (js.map (entry (labels w (up l f)))) := by
  induction js with
  | nil => rfl
  | cons j rest ih =>
    obtain ⟨hj,tail⟩ := List.forall_mem_cons.mp h
    have eq := (level w db l f j).mp hj
    have index : (children (labels w f) j).1 = j := rfl
    simp only [List.map_cons,parents,index,eq.2.2,ih tail,entry]
    rfl

theorem complete (height : ℕ) (h : Loaded w (reduce height l f) (logged db)) :
    (∀ i < 2^height, Loaded w (f i) (logged db)) ∧
      run db (value w (reduce height l f)) height l
        ((List.range (2^height)).map (entry (labels w f))) [] = true := by
  induction height generalizing f l with
  | zero =>
    refine ⟨fun i hi => ?_,?_⟩
    · rw [show i = 0 by simpa using hi]
      exact h
    rw [run,decide_eq_true_eq]
    exact ⟨rfl,rfl⟩
  | succ height ih =>
    rw [reduce] at h ⊢
    obtain ⟨parentsOk,next⟩ := ih _ _ h
    constructor
    · intro i hi
      rw [pow_succ] at hi
      obtain ⟨ha,hb,_⟩ := (level w db (l+1) f (i/2)).mp (parentsOk (i/2) (by omega))
      by_cases even : i%2 = 0
      · rwa [show 2*(i/2) = i by omega] at ha
      rwa [show 2*(i/2)+1 = i by omega] at hb
    have eq := ascend w db (l+1) f (List.range (2^height))
      (fun i mem => parentsOk i (List.mem_range.mp mem))
    rw [run,paired]
    simp only [eq]
    exact next

end
end FormalProof4FHE.HasteBoots.HayateTreeRun
