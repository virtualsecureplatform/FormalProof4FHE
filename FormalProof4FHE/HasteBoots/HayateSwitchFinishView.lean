module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishCalls

@[expose] public section
/-! Layout of a consumed residual and the loop invariants for its output. -/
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


def fac (u : Tensor n K) (i : ℕ) := (Shrink.storeTerm u).get i
def pair (f : Bool → K) : V := .vector 2 fun i => ext (f (decide (i = 1)))
def factors (u : Tensor n K) (i : ℕ) : V := pair (fac u i)
def tensor (u : Tensor n K) : V :=
  .data 0 fun
    | 0 => ext u.scale
    | 1 => .vector n (factors u)
    | _ => .empty

def sumTerms (ts : List (Tensor n K)) (j : ℕ) :=
  (ts.map fun u => u.value j).sum

structure Work where
  k : ℕ
  m : ℕ
  f : Fn
  x : K
  own : Bool
  ts : List (Tensor m K)
  us : List Pow

namespace Work
variable (w : Work)
variable (i j : ℕ)

structure Fits (w : Work) : Prop where
  pow : w.k = 2^w.m
  bits : w.m < 64

theorem pos (ok : w.Fits) : 0 < w.k := ok.pow.symm ▸ Nat.pow_pos (by decide : 0 < 2)
theorem small (ok : w.Fits) : w.k < 2^64 :=
  ok.pow.trans_lt (Nat.pow_lt_pow_right (by decide) ok.bits)

def t := w.ts[i]?.getD ⟨0,fun _ _ => 0⟩
def term := tensor (w.t i)
def cow : V := .data (if w.own then 1 else 0) (fun i => if i = 0 then arr w.k w.f else .empty)
def input : V :=
  .data 0 fun
    | 0 => w.cow
    | 1 => ext w.x
    | 2 => .vector w.ts.length w.term
    | 3 => powerList w.us
    | _ => .empty

def initial : Frame := ⟨0,[(1,w.input)],()⟩
def scaling (pc : ℕ := 11) (extra : Live Data := []) : Frame :=
  ⟨pc,[(1,w.input),(2,arr w.k (scale w.x w.f i)),(6,.iter w.k (ptr 2) i)] ++ extra,()⟩

def scaled (j : ℕ) := w.f j*w.x
def result (j : ℕ) := w.scaled j + sumTerms (w.ts.take i) j
def temp : Fn := if i = 0 then fun _ => 0 else (w.t (i-1)).value
def terms (pc : ℕ := 24) (extra : Live Data := []) : Frame :=
  ⟨pc,[(1,w.input),(2,arr w.k (w.result i)),(15,arr w.k (w.temp i)),
    (21,.iter w.ts.length w.term i)] ++ extra,()⟩

theorem scale_full : arr w.k (scale w.x w.f w.k) = arr w.k (w.result 0) := by
  refine arr_congr fun j lt => ?_
  simp [scale,lt,result,scaled,sumTerms]

theorem term_succ (h : i < w.ts.length) :
    w.result (i+1) = w.result i + (w.t i).value := by
  funext j
  rw [result,List.take_succ_eq_append_getElem h,Pi.add_apply,result,t,List.getElem?_eq_getElem h]
  simp only [sumTerms,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Option.getD_some,add_zero,add_assoc]

theorem temp_succ : w.temp (i+1) = (w.t i).value := by simp [temp]

end Work

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
