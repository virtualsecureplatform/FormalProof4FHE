module
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedNext
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameObserve

@[expose] public section
/-! Execute one closure call for each complete answer chunk, in
order. The flattened row index agrees with the coordinate order
used by the algebraic collapse. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model

def segment (xs : List K) (width i : ℕ) :=
  List.ofFn (fun r : Fin width => xs[i * width + r.val]?.getD 0)

def chunkDot (id : ℕ) (xs : List (Slot a)) : Option (Slot a) :=
  match id,xs with
  | 25,[v,.custom (.rows d γ)] =>
    let ys := elements v
    if ys.length = 2^d then
      (Arithmetic.checkedDot (Rust.takeN ys.length 0 ys)
        (fun i => eqWeight γ (bits i))).map scalar
    else none
  | _,_ => none

def runChunk (captured : Slot a) (xs : List K) : Option K := do
  let .custom (.scalar y) ← Code.evaluate (Code.plain chunkDot) Code.collapseChunk 2
    [captured,.pair (vector xs).cell .empty] | none
  pure y

theorem runChunk_eq (γ : Fin d → K) (xs : List K) (l : Fin n)
    (tail : ℕ → Slot a) (size : d < 64) :
    runChunk (.data 0 (fun | 0 => .custom (.rows d γ) | i+1 => tail i))
        (segment xs (2^d) l) = some (collapse γ (replies n d xs) l) := by
  let v := (vector (a := a) (segment xs (2^d) l)).cell
  let ys := elements v
  let w := Cell.custom (Atom.rows (a := a) d γ)
  let cap : Slot a := .data 0 (fun | 0 => w | i+1 => tail i)
  let args := [cap,Cell.pair v .empty]
  let vm := Code.plain (chunkDot (a := a))
  let m := Code.before vm Code.collapseChunk 0 args ()
  have h : Code.invoke vm Code.collapseChunk 1 args () =
      Code.resume 0 2 ((chunkDot 25 [v,w]).map (·,m)) := by rfl
  have len : ys.length = 2^d := by
    unfold ys v
    rw [elements_vector,segment,List.length_ofFn]
  have eq : chunkDot 25 [v,w] = some (scalar (dot (Rust.takeN ys.length 0 ys)
      (fun i => eqWeight γ (bits i)))) := by
    change (if ys.length = 2^d then _ else none) = _
    rw [ite_eq_left len,Arithmetic.checkedDot_eq (len.le.trans (Arithmetic.width_fit size))]
    rfl
  rw [eq] at h
  rw [runChunk]
  change (do
    let .custom (.scalar y) ← (Code.eval vm Code.collapseChunk 2 args ()).map Prod.fst | none
    pure y) = _
  rw [Code.eval,Code.invoke_add _ _ 1 1,h]
  change some (dot (Rust.takeN ys.length 0 ys)
    (fun i => eqWeight γ (bits i))) = _
  unfold ys v
  rw [elements_vector,segment,List.length_ofFn,take_ofFn,collapse_eq,combine,
    ← (bitIndex d).sum_comp,dot]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [replies,Equiv.symm_apply_apply,mul_comm]
  change _ * xs[l.val * 2^d + i.val]?.getD 0 =
    _ * xs[i.val + 2^d * l.val]?.getD 0
  rw [Nat.mul_comm,Nat.add_comm]
  rfl

def collectChunks (captured : Slot a) (xs : List K) (width : ℕ) : Option (List K) :=
  (List.finRange (xs.length / width)).mapM fun (i : Fin (xs.length / width)) =>
    runChunk captured (segment xs width i)

theorem map_some {β : Type} (f : Fin n → Option β) (g : Fin n → β)
    (eq : ∀ i, f i = some (g i)) :
    (List.finRange n).mapM f = some (List.ofFn g) := by
  rw [funext eq,List.ofFn_eq_map]
  exact List.mapM_pure (m := Option) (f := g)

theorem collectChunks_eq (γ : Fin d → K) (xs : List K)
    (get : ℕ → Slot a) (eq : get 0 = .custom (.rows d γ)) (size : d < 64) :
    collectChunks (.data 0 get) xs (2^d) =
      some (List.ofFn (collapse γ (replies (xs.length / 2^d) d xs))) := by
  unfold collectChunks
  apply map_some
  intro i
  have hc : get = fun | 0 => .custom (.rows d γ) | k+1 => get (k+1) := by
    funext k
    cases k
    · exact eq
    · rfl
  rw [hc]
  exact runChunk_eq _ _ _ (fun k => get (k+1)) size

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
