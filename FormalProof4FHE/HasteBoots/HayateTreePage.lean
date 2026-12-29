module
public import FormalProof4FHE.HasteBoots.HayateTreeRun

@[expose] public section
/-!
# From preprocessing to a checked opening of every position

The old cache belongs to the table. The new cache is the one
containing the preprocessing calls. There is no collision or
freshness assumption in this construction of the opening.
-/
namespace FormalProof4FHE.HasteBoots.HayateTreePage

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestRootProgram (program up reduce)
open WhirMultiProof (Cache node hashLeaves check Verified Raw)
open HayateHashProgram (value Fits Loaded fit_hash bind_fit loaded_hash)
open HayateDigestLog (logged)
open HayateTreeRun (labels)
open HayateLeaves (Tree Codec Reply)
open HayateBlocks (base)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 18500

variable {P : Type} (w : World) (db : Cache) (m : ℕ) (enc : ℕ → P → Input) (data : ℕ → P)

def leaves (i : ℕ) := WhirHonestRootProgram.hash (enc i (data i))

theorem collect (js : List ℕ)
    (ok : ∀ i ∈ js, Loaded w (leaves enc data i) (logged db)) :
    hashLeaves enc data db js = some (js.map (labels w (leaves enc data))) := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have eq := (loaded_hash w (enc i (data i)) (logged db)).mp head
    unfold logged at eq
    simp only [hashLeaves,eq,ih tail,List.map_cons]
    rfl

theorem opened (b : ℕ) (depth : b ≤ 32)
    (ok : Loaded w (program enc data b) (logged db)) :
    Verified enc data db (value w (program enc data b)) b (List.range (2^b)) [] := by
  obtain ⟨all,run⟩ := HayateTreeRun.complete w db 0 (leaves enc data) b ok
  refine ⟨_,collect w db enc data _ (fun i mem => all i (List.mem_range.mp mem)),?_⟩
  rw [check,Bool.and_eq_true_iff,decide_eq_true_eq,WhirHonestTree.zipped]
  exact ⟨⟨depth,List.range_ne_nil.mpr (by positivity),(List.length_map ..).symm,
    List.pairwise_lt_range,fun _ h => List.mem_range.mp h⟩,run⟩

theorem reduce_fit (small : 134 ≤ m) (b l : ℕ) (f : ℕ → Program Digest)
    (ok : ∀ i, Fits w (f i) m) : Fits w (reduce b l f) m := by
  induction b generalizing l f with
  | zero => exact ok 0
  | succ b ih =>
    rw [reduce]
    apply ih
    intro i
    rw [up,bind_fit,bind_fit,fit_hash]
    exact ⟨ok _,ok _,(WhirMultiProof.node_length ..).le.trans small,HayateHashInputs.internal _ _ _⟩

theorem fits (small : 134 ≤ m) (b : ℕ)
    (ok : ∀ i, (enc i (data i)).length ≤ m ∧ ¬ HayateDomains.challenge (enc i (data i))) :
    Fits w (program enc data b) m :=
  reduce_fit w m small b 0 _ (fun i => (fit_hash ..).mpr (ok i))

variable {n : ℕ} (lift : Bool) (ctx : Digest) (v : ℕ → Fin n → Raw)

def tree (b : ℕ) := program (base lift ctx n).encode v b

theorem fitsBase (small : 134 ≤ m) (len : 88+n*8 ≤ m) (b : ℕ) :
    Fits w (tree lift ctx v b) m := by
  refine fits _ _ _ _ small b ?_
  intro i
  cases lift with
  | true =>
    refine ⟨?_,HayateHashInputs.lifted ctx n i (v i)⟩
    rw [base,ite_eq_left rfl,HayateLeaves.column_length]
    omega
  | false =>
    let y : Fin n → Fin 1 → Raw := fun j _ => v i j
    refine ⟨?_,HayateHashInputs.key ctx n i y⟩
    change ((HayateLeaves.switching ctx n).encode i y).length ≤ m
    rw [HayateLeaves.switching_length]
    split <;> omega

theorem checked (old : Cache) (b : ℕ) (depth : b ≤ 32)
    (ok : Loaded w (tree lift ctx v b) (logged db)) :
    (Tree.mk old (value w (tree lift ctx v b))).checked (base lift ctx n) b db
      (List.range (2^b)) ⟨v,[]⟩ :=
  opened w db _ v b depth ok

end
end FormalProof4FHE.HasteBoots.HayateTreePage
