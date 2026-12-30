module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishAdd

@[expose] public section
/-! Exhaust the term iterator and collect exactly one output for each geometric power chunk. -/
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

namespace Finish
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Work
variable (w : Work)
variable (i : ℕ)

def cs := chunks w.us
def partialVec := geo (w.cs[i]?.getD [])
def total := w.result w.ts.length + series (w.cs.take i)

theorem total_zero : w.total 0 = w.result w.ts.length := by
  funext j
  simp [total,series]

theorem total_succ (h : i < w.cs.length) :
    w.total (i+1) = w.total i + w.partialVec i := by
  funext j
  rw [total,List.take_succ_eq_append_getElem h,total,partialVec,List.getElem?_eq_getElem h]
  simp only [Pi.add_apply,series,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Option.getD_some,add_zero,add_assoc]

theorem sum_at (h : i < w.cs.length) :
    sums w.k w.cs i = arr w.k (w.partialVec i) := by
  rw [lookup_sum _ _ _ h,partialVec,List.getElem?_eq_getElem h]
  rfl

def allSums := sums w.k w.cs

def powers (pc : ℕ := 54) (extra : Live Data := []) : Frame :=
  ⟨pc,[(2,arr w.k (w.total i)),(99,.iter w.cs.length w.allSums i)] ++ extra,()⟩

def toMap : Frame :=
  ⟨42,[(2,arr w.k (w.result w.ts.length)),(87,.word w.k),(91,.custom (.chunks w.cs))],()⟩

def mapped : Frame :=
  ⟨44,[(2,arr w.k (w.result w.ts.length)),(90,.vector w.cs.length w.allSums)],()⟩

theorem leave_terms : Path (w.terms w.ts.length) 7 w.toMap := by
  let n := w.ts.length
  let e := w.terms n 26 [(22,.absent)]
  have take : Path (w.terms n) 1 e := by
    intro b
    let m := (w.terms n).before vm Code.finish b 0
    change Code.Entry.has _ (Code.resume 22 26 (if n < n then
      some (.present (w.term n),m.write 21 (.iter n w.term (n+1))) else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact take.trans (k := 6) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

attribute [local irreducible] collect

theorem map_chunks : Path w.toMap 1 w.mapped := by
  intro b
  let m := w.toMap.before vm Code.finish b 0
  have cap : m.slots 95 = Worker.cap w.k := by
    change Cell.data 0 _ = Cell.data 0 _
    congr 1
    funext i
    cases i <;> rfl
  change Code.Entry.has _ (Code.resume 90 44 ((collect (m.slots 95) w.cs).map (·,m)))
  rw [cap,collect_eq]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem dispatch : Path (w.terms w.ts.length) 11 (w.powers 0) := by
  rw [powers,total_zero]
  exact (w.leave_terms.trans w.map_chunks).trans (k := 3) fun _ => ⟨rfl,rfl,rfl,rfl,trivial⟩

end Work

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
