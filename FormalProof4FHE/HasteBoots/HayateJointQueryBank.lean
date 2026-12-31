module
public import FormalProof4FHE.HasteBoots.HayateJointQueryTree

@[expose] public section
/-! Compute the public Merkle root once per bank, followed by the group digest and a tag for every slot. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Verifier (P)
open HayateWide (Reads)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor}
    {m n : ℕ} {api alt : Backend} {f : Feed} {rest : SetupTail}
    {keys : List Bytes} {A Y : Type} {w : A → Y} {I : Access A Y}

namespace PublicRows
variable {H G : Hash} {b : ℕ} {pk : HayateStatementWords.Key}
open Honest (tree input)

namespace Bank
variable (p : Bank i m b)

def reader (I : Access A Y) (a : Setup) : Reads A Y ((Fin m → Digest) × List Bytes) :=
  (readTree I a p.matrix).bind fun result =>
    let u := groupInput ⟨p.ctx,result.1.headD 0,p.sizes⟩
    (I.digest u).bind fun d =>
      let pick := fun j => slotInput d (p.slot j)
      (Query.all (fun j => I.digest (pick j))).bind fun tags =>
        .done (tags,result.2 ++ u :: List.ofFn pick)

theorem read (I : Access A Y) (w : A → Y) (a : Setup) :
    (p.reader I a).result w = (p.tags a (I.hash w),p.queries a (I.hash w)) ∧
    (p.reader I a).cost w ≤ (p.queries a (I.hash w)).length := by
  obtain ⟨tree,cost⟩ := readTree_ok I w a p.matrix
  simp only [reader,Reads.result_bind,Reads.cost_bind,Reads.cost,Reads.result,add_zero,tree,
    Query.all_result,Query.all_cost]
  refine ⟨rfl,?_⟩
  rw [queries,List.length_append,List.length_cons,List.length_ofFn,Nat.add_comm m]
  refine Nat.add_le_add cost (Nat.add_le_add (I.hash_cost _ _) ?_)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using!
    sum_le_sum (s := univ) (fun j _ => I.hash_cost w
      (slotInput (I.hash w (groupInput (p.header a (I.hash w)))) (p.slot j)))

theorem again (same : EqualOn H G (p.queries a H)) :
    p.queries a G = p.queries a H ∧ p.tags a G = p.tags a H := by
  have start : EqualOn H G (calls a H p.matrix) := same.left
  have tree : calls a G p.matrix = calls a H p.matrix := tree_again start
  have shape : p.header a G = p.header a H := by
    rw [header,header,commit,Honest.root_again start]
    rfl
  have tag := same.right _ List.mem_cons_self
  change G (groupInput (p.header a H)) = H (groupInput (p.header a H)) at tag
  refine ⟨by rw [queries,queries,tree,shape,tag],?_⟩
  funext j
  rw [tags,tags,digest,digest,shape,tag]
  exact same.right _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩))

end Bank

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
