module
public import FormalProof4FHE.TFHE.PBSParityWalkCover
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ParityWalk
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (os : List Op)
open Sparse (issued)
set_option exponentiation.threshold 18000
local notation "G" => os.length
local notation "op" => ((0,0) : Op)
local notation "L" => os.reverse
local notation "H" => menu (List.length L) (cutoff (List.length L))

def low := Hybrid.mean rows fun a : Hybrid.Base n =>
  let C := issued t a.1 (Hybrid.input bits a) L
  𝔼 u, flag (Greedy.short (C u) ∨ Letters.event (C u) H)

theorem tape (hn : G ≤ 2^40) (hg : 5325 ≤ G)
    (hl : Fiber.linked os) (hb : ∀ o ∈ os, o = op) :
    low rows bits t os ≤ 230/2^40 + 1/2^45 := by
  have hh := Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    both a.1 t (Hybrid.input bits a) L (by simpa) (by simpa) (by simpa)
      (fun o h => hb o (List.mem_reverse.mp h)))
  rw [Hybrid.mean_add,Logged.normalized] at hh
  have he := Sparse.fixed (n:=n) rows
    (fun s R r => flag (¬Greedy.cool (secret s) t r R)) (fun s r => Greedy.bad (secret s) t r)
  exact hh.trans ((add_le_add he le_rfl).trans (by norm_num))

def lost {v : ℕ} (cs : Fin v → Cipher) := Greedy.short cs ∨ edge cs (cutoff v)

def risk := Hybrid.mean rows fun a : Hybrid.Base n =>
  𝔼 u, flag (lost (issued t a.1 (Hybrid.input bits a) L u))

theorem cover :
    risk rows bits t os ≤ low rows bits t os + Sparse.risk rows bits t os 72 := by
  unfold risk low Sparse.risk
  rw [←Hybrid.mean_add]
  refine Hybrid.mean_le rows fun _ => ?_
  rw [←Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun _ _ => flag_union fun h => ?_
  rcases h with h|h
  · exact .inl (.inl h)
  rcases restrict _ _ h with h|h
  · exact .inr h
  exact .inl (.inr h)
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
