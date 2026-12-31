module
public import FormalProof4FHE.HasteBoots.HayateJointPackedAfterBound
public import FormalProof4FHE.HasteBoots.HayateSwitchReadHonest
public import FormalProof4FHE.HasteBoots.HayateSwitchReadPacket
public import FormalProof4FHE.HasteBoots.HayateSwitchRerun

@[expose] public section
/-! Compose decision trees for heterogeneously sized sets of group openings. The output list retains physical group order. -/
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

namespace Query
variable {V : Type} {r : ℕ}

def all : {r : ℕ} → (Fin r → Reads A Y V) → Reads A Y (Fin r → V)
  | 0,_ => .done Fin.elim0
  | r+1,j => (j 0).bind fun x => (all (fun i : Fin r => j i.succ)).bind fun xs =>
      .done (Fin.cons x xs)

theorem all_result (w : A → Y) (j : Fin r → Reads A Y V) :
    (all j).result w = fun i => (j i).result w := by
  induction r with
  | zero => exact Subsingleton.elim _ _
  | succ r ih =>
    rw [all,Reads.result_bind,Reads.result_bind,Reads.result,ih]
    funext i
    cases i using Fin.cases <;> simp

theorem all_cost (w : A → Y) (j : Fin r → Reads A Y V) :
    (all j).cost w = ∑ i, (j i).cost w := by
  induction r with
  | zero => simp [all,Reads.cost]
  | succ r ih =>
    rw [all,Reads.cost_bind,Reads.cost_bind,Reads.cost,ih,Fin.sum_univ_succ,add_zero]

theorem flat_cost (j : Fin r → Reads A Y V) (f : Fin r → List Bytes)
    (bound : ∀ i, (j i).cost w ≤ (f i).length) :
    (all j).cost w ≤ (List.ofFn f).flatten.length := by
  rw [all_cost,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  exact sum_le_sum fun i _ => bound i

end Query

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
