module
public import FormalProof4FHE.TFHE.PBSGreedyMoment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Greedy
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (os : List Op)
open Sparse (issued)
set_option exponentiation.threshold 18000
local notation "G" => os.length

def loss := Hybrid.mean rows fun a : Hybrid.Base n =>
  𝔼 u, flag (short (issued t a.1 (Hybrid.input bits a) os.reverse u))

/-- A single exceptional tape charge suffices for all linked lengths. -/
theorem rank (hl : Fiber.linked os) (hg : 5325 ≤ G) :
    loss rows bits t os ≤ 230/2^40 := by
  have hh := Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    point t a.1 (Hybrid.input bits a) os.reverse (by simpa) (by simpa))
  rw [Hybrid.mean_add,Logged.normalized] at hh
  have he := Sparse.fixed (n:=n) rows
    (fun s R r => flag (¬cool (secret s) t r R)) (fun s r => bad (secret s) t r)
  exact hh.trans ((add_le_add he le_rfl).trans (by norm_num))

def many {v : ℕ} (cs : Fin v → Cipher) :=
  ∃ d : ℕ, 2^(d*(v-5268)) < ((Harmonic.residual (requests cs)).filter (Quarter.grid d)).card

theorem covered {v : ℕ} (cs : Fin v → Cipher) (h : many cs) : short cs := by
  obtain ⟨d,hd⟩ := h
  by_contra hn
  have he : 5268 ≤ count cs := le_of_not_gt hn
  exact hd.not_ge ((grid cs d).trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (Nat.mul_le_mul_left d (Nat.sub_le_sub_left he v))))

theorem simultaneous (hl : Fiber.linked os) (hg : 5325 ≤ G) :
    (Hybrid.mean rows fun a : Hybrid.Base n =>
      𝔼 u, flag (many (issued t a.1 (Hybrid.input bits a) os.reverse u))) ≤ 230/2^40 :=
  (Hybrid.mean_le rows (fun _ => Finset.expect_le_expect
    (fun _ _ => monoFlag (covered _)))).trans (rank rows bits t os hl hg)
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
