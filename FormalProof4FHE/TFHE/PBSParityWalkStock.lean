module
public import FormalProof4FHE.TFHE.PBSParityWalkTape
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

theorem program (hn : G ≤ 2^40) (hg : 5325 ≤ G)
    (hl : Fiber.linked os) (hb : ∀ o ∈ os, o = op) :
    risk rows bits t os ≤ 231/2^40 := by
  refine (cover rows bits t os).trans ((add_le_add
    (tape rows bits t os hn hg hl hb) (Distance.base72 rows bits t os hl hn)).trans ?_)
  have hh : (G:ℝ) ≤ 2^40 := by exact_mod_cast hn
  linarith only [hh]

theorem chain_bound (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 2^40) :
    risk rows bits t (chain g) ≤ 231/2^40 :=
  program rows bits t (chain g) (by simpa [chain]) (by simpa [chain]) (Fiber.self_linked g)
    (fun _ ho => (List.mem_replicate.mp ho).2)
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
