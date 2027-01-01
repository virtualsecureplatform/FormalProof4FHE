module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixObserved

@[expose] public section
/-! A bounded adaptive reader retaining its byte inputs on a truncated path. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open Filter
open HayateWide (Reads)
open Wire (Bytes)
open ByteOracle (Address)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed (RawStream)
open ByteOracle.Xof.Deferred.Packed
open ByteOracle.Xof.Deferred.Packed.Adaptive
open Submission (full)
namespace Caller.Capped
open MachineCode.Queries (visited visited_bind visited_length)
variable {α T X Y : Type} {w : World} {n d L : ℕ} {x : X} {y : Y}
    {xs ys zs : List Bytes} {p : Program L X} {q : Program L (Option X)}
/-- Execute at most the first n queries and retain their byte addresses.
A return at the exact limit is distinguished from an unfinished query. -/
def limit {A B : Type} (key : A → Bytes) :
    ℕ → Reads A B X → Reads A B (Option X × List Bytes)
  | _, .done x => .done (some x,[])
  | 0, .ask .. => .done (none,[])
  | n+1, .ask a f => .ask a fun b =>
      (limit key n (f b)).bind fun z => .done (z.1,key a :: z.2)

theorem limit_result {A B : Type} (t : A → B) (key : A → Bytes) (p : Reads A B X)
    (n : ℕ) :
    (limit key n p).result t =
      (if p.cost t ≤ n then some (p.result t) else none,(visited t key p).take n) := by
  induction p generalizing n with
  | done => simp [limit,Reads.result,Reads.cost,visited]
  | ask a f ih =>
    cases n with
    | zero => simp [limit,Reads.cost,Reads.result]
    | succ n =>
      simp only [limit,Reads.result,Reads.cost,Reads.result_bind,ih,visited,
        List.take_succ_cons,Nat.add_le_add_iff_right]

theorem limit_cost {A B : Type} (t : A → B) (key : A → Bytes) (p : Reads A B X)
    (n : ℕ) : (limit key n p).cost t = min (p.cost t) n := by
  induction p generalizing n with
  | done => simp [limit,Reads.cost]
  | ask a f ih =>
    cases n with
    | zero => simp [limit,Reads.cost]
    | succ n =>
      simp only [limit,Reads.cost,Reads.cost_bind,ih]
      omega

def quota : ℕ := 2^38
def cap : ℕ := quota + 2^31

def inspect (p : Program full X) : Program full (Option X × List Bytes) :=
  fun d u => limit (ByteOracle.bytes full) cap (p d u)

theorem inspected (p : Program full X) (w : World) (d : ℕ) :
    ((inspect p).eval w d).result (table full w) =
      (if (p.eval w d).cost (table full w) ≤ cap
       then some ((p.eval w d).result (table full w)) else none,(requests p w d).take cap) :=
  limit_result _ _ _ _

theorem inspect_cost (p : Program full X) (w : World) (d : ℕ) :
    ((inspect p).eval w d).cost (table full w) = min ((p.eval w d).cost (table full w)) cap :=
  limit_cost _ _ _ _
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
