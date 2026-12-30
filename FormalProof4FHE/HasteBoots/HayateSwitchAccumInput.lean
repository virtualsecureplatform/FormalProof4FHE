module
public import FormalProof4FHE.HasteBoots.HayateSwitchAccumPush

@[expose] public section
/-! Flat input buffers shared with Claims::batch. The zip skips the
target and the point evaluations. Repeated queries use a single
coefficient, at their rank among the distinct sorted columns. -/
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

namespace Accum
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}


open Linked (coeffArray)

structure Input (p : Plan K) where
  enc : Encoder p
  z : p.Points
  ids : p.Draws
  β : p.Coeff ids

namespace Input

variable (s : Input p)

abbrev S := picks s.ids
abbrev Rank := Fin s.S.card
abbrev item (i : s.Rank) := s.S.orderIsoOfFin rfl i
abbrev index (i : s.Rank) := (s.item i).val
abbrev weight (i : s.Rank) := s.β (some (.inr (s.item i)))
abbrev scalar (i : Fin p.t) := s.β (some (.inl i))

def point (i : ℕ) : V p :=
  if h : i < p.t then .custom (.point (s.z ⟨i,h⟩)) else .empty

def col (i : ℕ) : V p :=
  if h : i < s.S.card then .word (s.index ⟨i,h⟩).val else .empty

def element (i : ℕ) : V p :=
  if h : i < p.t + s.S.card + 1 then ext (coeffArray (p := p) s.ids s.β ⟨i,h⟩) else .empty

def claims : V p :=
  .data 0 fun
    | 1 => .vector p.t s.point
    | 2 => .vector s.S.card s.col
    | _ => .empty

def coeffs : V p := .vector (p.t+s.S.card+1) s.element

def zipped (i : ℕ) : V p := .pair (s.col i) (s.element (1+p.t+i))
def sampled (i : ℕ) : V p := .pair (s.point i) (s.element (1+i))

theorem head : s.element 0 = ext (s.β none) := by
  rw [element,dite_eq_left (Nat.zero_lt_succ _)]
  have key := target_first (t := p.t) s.S (coeffArray (p := p) s.ids s.β)
  simp only [coeffArray,S,Equiv.apply_symm_apply] at key
  rw [key]
  rfl

theorem sampled_eq (i : Fin p.t) :
    s.sampled i = .pair (.custom (.point (s.z i))) (ext (s.scalar i)) := by
  have key := sample_offset (t := p.t) s.S (coeffArray (p := p) s.ids s.β) i
  simp only [coeffArray,S,Equiv.apply_symm_apply] at key
  have le : 1+i.val < p.t+s.S.card+1 := by omega
  rw [sampled,point,dite_eq_left i.isLt,element,dite_eq_left le,scalar,key]
  congr 3
  apply Fin.ext
  simp [Nat.add_comm]

theorem zipped_eq (i : s.Rank) :
    s.zipped i = .pair (.word (s.index i)) (ext (s.weight i)) := by
  have key := queried_offset (t := p.t) s.S (coeffArray (p := p) s.ids s.β) i
  simp only [coeffArray,S,Equiv.apply_symm_apply] at key
  have le : 1+p.t+i.val < p.t+s.S.card+1 := by omega
  rw [zipped,col,dite_eq_left i.isLt,element,dite_eq_left le,weight,item,key]
  congr 3
  apply Fin.ext
  simp [Nat.add_comm,Nat.add_assoc]

def terms : TermsOf p := List.ofFn fun i => equalityTerm (s.z i) (s.scalar i)

def powers (i : s.Rank) :=
  HayateSwitch.window s.enc.g s.enc.a (s.index i) (s.weight i)

theorem flat : (List.ofFn s.powers).flatten = s.enc.columns s.ids s.β := by
  rw [Encoding.columns,List.flatMap_def,List.map_ofFn]
  rfl

end Input

end Accum

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
