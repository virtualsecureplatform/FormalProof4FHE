module
public import FormalProof4FHE.TFHE.PBSReuseDistinguish
public import FormalProof4FHE.TFHE.PBSHybridStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Reuse
open Double Triple.Dormant Hybrid Transcript Harmonic
open scoped Classical
set_option exponentiation.threshold 250000

variable (t : Twiddles) {n : ℕ} (bits : Fin (n + 1) → Bool) (rows : RowLaws stock)

/-- Joint `2^-40` certification for ANY arbitrary-wiring NAND circuit of up to
`2^149` distinct gates at radius `1/42` turn, under a `1/2^41` distinguishing
advantage between fresh per-gate KSK masks and the single reused stock KSK table. -/
theorem joint40_42 (os : List Op)
    (hm : (Cone.distinct n os).length ≤ 2 ^ 149)
    (hadv : distinguish t 42 bits rows (Cone.distinct n os) ≤ 1 / 2 ^ 41) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ 1 / 2 ^ 40 := by
  have h1 := compact_le t 42 bits rows Hybrid.budget42 os
  have hm' : ((Cone.distinct n os).length : ℝ) ≤ (2 : ℝ) ^ 149 := by exact_mod_cast hm
  have hmul : ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 190 : ℝ) ≤ 1 / 2 ^ 41 := by
    calc
      ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 190 : ℝ)
        ≤ (2 : ℝ) ^ 149 * (1 / 2 ^ 190 : ℝ) :=
          mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = 1 / 2 ^ 41 := by norm_num
  linarith only [h1, hmul, hadv]

/-- Joint `2^-40` certification up to `2^143` distinct gates at radius `1/44` turn. -/
theorem joint40_44 (os : List Op)
    (hm : (Cone.distinct n os).length ≤ 2 ^ 143)
    (hadv : distinguish t 44 bits rows (Cone.distinct n os) ≤ 1 / 2 ^ 41) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤ 1 / 2 ^ 40 := by
  have h1 := compact_le t 44 bits rows Hybrid.budget44 os
  have hm' : ((Cone.distinct n os).length : ℝ) ≤ (2 : ℝ) ^ 143 := by exact_mod_cast hm
  have hmul : ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 184 : ℝ) ≤ 1 / 2 ^ 41 := by
    calc
      ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 184 : ℝ)
        ≤ (2 : ℝ) ^ 143 * (1 / 2 ^ 184 : ℝ) :=
          mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = 1 / 2 ^ 41 := by norm_num
  linarith only [h1, hmul, hadv]

/-- Joint `2^-40` certification up to `2^107` distinct gates at radius `1/48` turn. -/
theorem joint40_48 (os : List Op)
    (hm : (Cone.distinct n os).length ≤ 2 ^ 107)
    (hadv : distinguish t 48 bits rows (Cone.distinct n os) ≤ 1 / 2 ^ 41) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤ 1 / 2 ^ 40 := by
  have h1 := compact_le t 48 bits rows Hybrid.budget48 os
  have hm' : ((Cone.distinct n os).length : ℝ) ≤ (2 : ℝ) ^ 107 := by exact_mod_cast hm
  have hmul : ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 148 : ℝ) ≤ 1 / 2 ^ 41 := by
    calc
      ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 148 : ℝ)
        ≤ (2 : ℝ) ^ 107 * (1 / 2 ^ 148 : ℝ) :=
          mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = 1 / 2 ^ 41 := by norm_num
  linarith only [h1, hmul, hadv]

/-- Joint `2^-40` certification up to `2^61` distinct gates at radius `1/55` turn. -/
theorem joint40_55 (os : List Op)
    (hm : (Cone.distinct n os).length ≤ 2 ^ 61)
    (hadv : distinguish t 55 bits rows (Cone.distinct n os) ≤ 1 / 2 ^ 41) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ 1 / 2 ^ 40 := by
  have h1 := compact_le t 55 bits rows Hybrid.budget55 os
  have hm' : ((Cone.distinct n os).length : ℝ) ≤ (2 : ℝ) ^ 61 := by exact_mod_cast hm
  have hmul : ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 102 : ℝ) ≤ 1 / 2 ^ 41 := by
    calc
      ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 102 : ℝ)
        ≤ (2 : ℝ) ^ 61 * (1 / 2 ^ 102 : ℝ) :=
          mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = 1 / 2 ^ 41 := by norm_num
  linarith only [h1, hmul, hadv]

/-- Joint `2^-40` certification up to `2^8 = 256` distinct gates at radius `1/69` turn. -/
theorem joint40_69 (os : List Op)
    (hm : (Cone.distinct n os).length ≤ 2 ^ 8)
    (hadv : distinguish t 69 bits rows (Cone.distinct n os) ≤ 1 / 2 ^ 41) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ 1 / 2 ^ 40 := by
  have h1 := compact_le t 69 bits rows Hybrid.budget69 os
  have hm' : ((Cone.distinct n os).length : ℝ) ≤ (2 : ℝ) ^ 8 := by exact_mod_cast hm
  have hmul : ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 49 : ℝ) ≤ 1 / 2 ^ 41 := by
    calc
      ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 49 : ℝ)
        ≤ (2 : ℝ) ^ 8 * (1 / 2 ^ 49 : ℝ) :=
          mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = 1 / 2 ^ 41 := by norm_num
  linarith only [h1, hmul, hadv]

/-- Per-gate `M / 2^40` certification for ANY arbitrary-wiring NAND circuit of
ARBITRARY size `M = (Cone.distinct n os).length` at any radius `42 ≤ d ≤ 72`,
whenever the KSK-reuse distinguishing advantage is at most `M / 2^41`. -/
theorem perGate40_range (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72) (os : List Op)
    (hadv : distinguish t 72 bits rows (Cone.distinct n os) ≤
      (Cone.distinct n os).length * (1 / 2 ^ 41)) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      (Cone.distinct n os).length * (1 / 2 ^ 40) := by
  refine (measureReal_mono (Margin.shrink bits t hd hu os)).trans ?_
  have h1 := compact_le t 72 bits rows Hybrid.budget72 os
  have hnn : (0 : ℝ) ≤ ((Cone.distinct n os).length : ℝ) := Nat.cast_nonneg _
  have hle : ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 42 : ℝ) +
      ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 41 : ℝ) ≤
      ((Cone.distinct n os).length : ℝ) * (1 / 2 ^ 40 : ℝ) := by
    nlinarith only [hnn]
  linarith only [h1, hadv, hle]

/-- Per-gate `os.length / 2^40` certification without cone compression. -/
theorem perGate40_raw (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72) (os : List Op)
    (hadv : distinguish t 72 bits rows os ≤ os.length * (1 / 2 ^ 41)) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1 / 2 ^ 40) := by
  refine (measureReal_mono (Margin.shrink bits t hd hu os)).trans ?_
  have h1 := stock_le t 72 bits rows Hybrid.budget72 os
  have hnn : (0 : ℝ) ≤ (os.length : ℝ) := Nat.cast_nonneg _
  have hle : (os.length : ℝ) * (1 / 2 ^ 42 : ℝ) +
      (os.length : ℝ) * (1 / 2 ^ 41 : ℝ) ≤
      (os.length : ℝ) * (1 / 2 ^ 40 : ℝ) := by
    nlinarith only [hnn]
  linarith only [h1, hadv, hle]

/-- User-facing numbered-program bridge (`Program.failure`): joint `2^-40` for any
valid numbered NAND program of up to `2^149` distinct gates at radius `1/42` turn. -/
theorem program_joint40_42 (g : List Op) (hv : Program.valid (n + 1) g)
    (hm : (Cone.distinct n (Program.program (n + 1) g)).length ≤ 2 ^ 149)
    (hadv : distinguish t 42 bits rows (Cone.distinct n (Program.program (n + 1) g)) ≤
      1 / 2 ^ 41) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Program.failure bits t 42 g)) ≤ 1 / 2 ^ 40 := by
  have heq : Set.ofPred (Program.failure bits t 42 g) =
      Set.ofPred (Tilt.failure bits t 42 (Program.program (n + 1) g)) := by
    ext v
    exact Program.equivalent bits t g hv v
  rw [heq]
  exact joint40_42 t bits rows (Program.program (n + 1) g) hm hadv

/-- User-facing numbered-program bridge (`Program.failure`): per-gate `g.length / 2^40`
for any valid numbered NAND program of arbitrary length and wiring at `42 ≤ d ≤ 72`. -/
theorem program_perGate40 (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72)
    (g : List Op) (hv : Program.valid (n + 1) g)
    (hadv : distinguish t 72 bits rows (Cone.distinct n (Program.program (n + 1) g)) ≤
      (Cone.distinct n (Program.program (n + 1) g)).length * (1 / 2 ^ 41)) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Program.failure bits t d g)) ≤
      g.length * (1 / 2 ^ 40) := by
  have heq : Set.ofPred (Program.failure bits t d g) =
      Set.ofPred (Tilt.failure bits t d (Program.program (n + 1) g)) := by
    ext v
    exact Program.equivalent bits t g hv v
  rw [heq]
  refine (perGate40_range t bits rows d hd hu (Program.program (n + 1) g) hadv).trans ?_
  have hsz : (Cone.distinct n (Program.program (n + 1) g)).length ≤ g.length := by
    simpa only [Program.length_program] using Chronology.size n (Program.program (n + 1) g)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsz) (by positivity)

end Circuit.Reuse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
