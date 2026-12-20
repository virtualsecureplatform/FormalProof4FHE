module
public import FormalProof4FHE.TFHE.PBSFrontierRules
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Frontier
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high)
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q k K b e m u g : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "T" => expr n (o::os) 0

theorem expand {a : Price} {c : ℚ} (ha : a.valid u c)
    (hn : (pool T).card ≤ a.length)
    {r : ℕ} (hf : (front T).card ≤ K)
    (hs : (nodes T).length + 2 ≤ a.start+a.room)
    (he : 2*(pool T).card < (r+1)*(r+1)) (hr : K+r ≤ a.room)
    (hk : K ≤ a.room-2) :
    checked n u c (o::os) := by
  have hh := Balanced.rearrange T hf hs he hr
  refine allows ha (Or.inr (Or.inr ⟨(Expansion.code_length T).trans_le hn,
    Relabel.order (graph n (Expansion.code T)).toFinset n,?_⟩))
  intro v hv a' hl hd
  obtain ⟨hx,hy⟩ := hh v hv a' hl hd
  exact ⟨hx.trans hk,hy⟩

theorem from_nodes {a : Price} {c : ℚ} (ha : a.valid u c)
    {r : ℕ} (hn : (nodes T).length ≤ g) (hl : g ≤ a.length)
    (hf : g+1 ≤ 2*K) (hs : g+2 ≤ a.start+a.room)
    (he : 2*g < (r+1)*(r+1)) (hr : K+r ≤ a.room) (hk : K ≤ a.room-2) :
    checked n u c (o::os) := by
  have hp := Expansion.capacity T
  have hx := Expansion.small T
  exact expand os o ha (by omega) (K := K) (r := r)
    (by omega) (by omega) (by omega) hr hk

theorem shallow (h : Layer.depth (o::os) 0 ≤ 12) :
    (nodes (expr n (o::os) 0)).length ≤ 4095 := by
  have h₁ := Expansion.size T
  have h₂ : Expansion.depth T ≤ 12 := (shape n _ 0).2.trans_le h
  have h₃ := h₁.trans (Nat.pow_le_pow_right (by decide) h₂)
  norm_num at h₃
  omega
end Circuit.Frontier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
