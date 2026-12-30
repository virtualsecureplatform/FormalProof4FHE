module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeOpen
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeRun
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameObserve

@[expose] public section
/-! Contiguous columns in an opening. Complete outer chunks follow
the order of the sampled indices. Inside a sextic column each group
of six words supplies one element of the extension field. -/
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

namespace Columns
open InputIndexedOracle (Byte Input)
open WhirMultiProof (Raw raw array)
open TranscriptFrame (littleEndian sized)
open NativeTranscript (utf8)
open WhirMultiProof (baseValue)
variable {n d width : ℕ}


def pieces (width : ℕ) (xs : List Raw) : List (List Raw) :=
  List.ofFn (fun i : Fin (xs.length / width) =>
    List.ofFn fun j : Fin width => xs[width*i.val+j.val]?.getD 0)

theorem pieces_eq (xs : List Raw) (ids : List ℕ)
    (size : xs.length = width*ids.length) (pos : 0 < width) (nodup : ids.Nodup) :
    pieces width xs = ids.map (fun i => List.ofFn (unpack width ids xs i)) := by
  rw [pieces,size,Nat.mul_div_cancel_left _ pos]
  apply List.ext_getElem
  · simp
  intro i _ _
  rw [List.getElem_map,List.getElem_ofFn]
  apply congrArg _
  funext j
  rw [unpack,nodup.idxOf_getElem]

theorem six (v : Column (n*6)) :
    pieces 6 (List.ofFn v) = List.ofFn (fun i : Fin n => List.ofFn
      (fun j : Fin 6 => v (finProdFinEquiv (i,j)))) := by
  rw [pieces,List.length_ofFn,Nat.mul_div_cancel _ (by decide)]
  apply congrArg _
  funext i
  apply congrArg _
  funext j
  have bound : 6*i.val+j.val < n*6 := by omega
  rw [List.getElem?_ofFn,dite_eq_left bound]
  apply congrArg v
  exact Fin.ext (by simp [finProdFinEquiv,Nat.add_comm])

def weights (γ : Fin d → K) := List.ofFn fun i : Fin (2^d) => eqWeight γ (bits i)

theorem sumPairs {A B : Type} (x : Fin n → A) (y : Fin n → B) (f : A × B → K) :
    (((List.ofFn x).zip (List.ofFn y)).map f).sum = ∑ i, f (x i,y i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.zip_cons_cons,List.map_cons,List.sum_cons,
      Fin.sum_univ_succ,ih]

def baseTerm (wx : K × Raw) := wx.1 * algebraMap Goldilocks K (baseValue wx.2)
def extTerm (wx : K × List Raw) := wx.1 * Wire.value (Rust.takeN 6 0 wx.2)

theorem base_eq (γ : Fin d → K) (v : Column (2^d)) :
    (((weights γ).zip (List.ofFn v)).map baseTerm).sum =
      Wire.values γ baseColumn v := by
  rw [weights,sumPairs,Wire.values]
  apply sum_congr rfl
  intro i _
  change _ = _ * algebraMap Goldilocks K
    (baseValue (v ((bitIndex d).symm ((bitIndex d) i))))
  rw [Equiv.symm_apply_apply]
  rfl

theorem ext_eq (γ : Fin d → K) (v : Column (2^d * 6)) :
    (((weights γ).zip (pieces 6 (List.ofFn v))).map extTerm).sum =
      Wire.values γ (extColumn HayateGoldSix.basis) v := by
  rw [weights,six,sumPairs,Wire.values]
  apply sum_congr rfl
  intro i _
  rw [extTerm]
  dsimp only
  rw [take_ofFn,extColumn]
  change _ = _ * HayateGoldSix.basis.equivFun.symm (fun j =>
    baseValue (v (finProdFinEquiv ((bitIndex d).symm ((bitIndex d) i),j))))
  simp only [Equiv.symm_apply_apply]
  rfl

end Columns

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
