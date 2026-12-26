module
public import FormalProof4FHE.TFHE.PBSPinnedAvailable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pinned
open Triple.Dormant Nibble
open Hybrid (Registers)
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op)
variable {ι : Type} (P : ι → ℕ)
open scoped Classical
variable (p q r : ℕ)
local notation "law" => stockLaw rows (n+1)
local notation "J" => fun l => Measure.real law (Set.ofPred (Tilt.failure bits t d l))

theorem cells2_at42 (hl : os.length ≤ 2^40) :
    interval t 42 bits rows os 88 (dynamic 2) :=
  adaptive_interval t 42 bits rows os 190 193 88 2 _ Hybrid.budget42
    (by decide) hl (by norm_num)

theorem cells2_at44 (hl : os.length ≤ 2^40) :
    interval t 44 bits rows os 82 (dynamic 2) :=
  adaptive_interval t 44 bits rows os 184 195 82 2 _ Hybrid.budget44
    (by decide) hl (by norm_num)

theorem cells2_at48 (hl : os.length ≤ 2^40) :
    interval t 48 bits rows os 46 (dynamic 2) :=
  adaptive_interval t 48 bits rows os 148 159 46 2 _ Hybrid.budget48
    (by decide) hl (by norm_num)

theorem cells4_at42 (hl : os.length ≤ 2^13) :
    interval t 42 bits rows os 94 (dynamic 4) :=
  adaptive_interval t 42 bits rows os 190 193 94 4 _ Hybrid.budget42
    (by decide) hl (by norm_num)

theorem cells4_at44 (hl : os.length ≤ 2^13) :
    interval t 44 bits rows os 88 (dynamic 4) :=
  adaptive_interval t 44 bits rows os 184 195 88 4 _ Hybrid.budget44
    (by decide) hl (by norm_num)

theorem cells4_at48 (hl : os.length ≤ 2^13) :
    interval t 48 bits rows os 52 (dynamic 4) :=
  adaptive_interval t 48 bits rows os 148 159 52 4 _ Hybrid.budget48
    (by decide) hl (by norm_num)

theorem cells6_at42 (hl : os.length ≤ 2^13) :
    interval t 42 bits rows os 46 (dynamic 6) :=
  adaptive_interval t 42 bits rows os 190 193 46 6 _ Hybrid.budget42
    (by decide) hl (by norm_num)

theorem fixed42 (plan : List Op → Op → Fin 12 → ℕ) :
    interval t 42 bits rows os 58 (fixed plan) :=
  fixed_interval t 42 bits rows os 190 193 58 plan Hybrid.budget42
    (by decide) (by norm_num [cost])

theorem fixed44 (plan : List Op → Op → Fin 12 → ℕ) :
    interval t 44 bits rows os 52 (fixed plan) :=
  fixed_interval t 44 bits rows os 184 195 52 plan Hybrid.budget44
    (by decide) (by norm_num [cost])

theorem fixed48 (plan : List Op → Op → Fin 9 → ℕ) :
    interval t 48 bits rows os 49 (fixed plan) :=
  fixed_interval t 48 bits rows os 148 159 49 plan Hybrid.budget48
    (by decide) (by norm_num [cost])
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
