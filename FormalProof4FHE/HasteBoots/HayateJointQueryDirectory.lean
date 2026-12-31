module
public import FormalProof4FHE.HasteBoots.HayateJointQueryOpening

@[expose] public section
/-! Read group digests once and resolve every slot in table order, preserving the verifier’s exact list of hash inputs. -/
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

open WhirTableSlots (Tables)
namespace Directory
variable {t cap : ℕ} (u : Tables t) (ok : WhirTableSlots.Valid u cap) (fit : cap < 2^64)
    {H G : Hash}

def firstKeys (g : Group u) := groupInput (shape u ok fit g)
def secondKeys (v : Group u → Digest) (j : Fin t) := slotInput (v (group u j)) (u.desc j).slot

def reader (I : Access A Y) : Reads A Y (List Bytes × Bool) :=
  (Query.all (fun g => I.digest (firstKeys u ok fit g))).bind fun v =>
    (Query.all (fun j => I.digest (secondKeys u v j))).bind fun hs =>
      .done (List.ofFn (firstKeys u ok fit) ++ List.ofFn (secondKeys u v),
        decide (∀ g s, let j := owner u ok ⟨g,s⟩; hs j = u.commit j))

theorem reader_spec (I : Access A Y) (w : A → Y) :
    (reader u ok fit I).result w =
      (queries u ok fit (I.hash w),decide (resolve u ok fit (I.hash w))) ∧
    (reader u ok fit I).cost w ≤ (queries u ok fit (I.hash w)).length := by
  simp only [reader,Reads.result_bind,Reads.cost_bind,Reads.result,Reads.cost,
    Query.all_result,Query.all_cost,add_zero]
  refine ⟨Prod.ext rfl ?_,?_⟩
  · apply decide_eq_decide.mpr
    unfold resolve
    simp only [secondKeys,owner_group,firstKeys,digest,Access.hash]
  simp only [queries,List.length_append,List.length_ofFn]
  apply Nat.add_le_add
  · simpa only [sum_const,card_univ,smul_eq_mul,mul_one,Group,Fintype.card_fin]
      using sum_le_sum (s := univ) (fun g _ => I.hash_cost w (firstKeys u ok fit g))
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one,Fintype.card_fin,Access.hash]
    using sum_le_sum (s := univ) (fun j _ => I.hash_cost w
      (secondKeys u (fun g => I.hash w (firstKeys u ok fit g)) j))

end Directory

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
