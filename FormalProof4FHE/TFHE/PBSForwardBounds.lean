module
public import FormalProof4FHE.TFHE.PBSForwardEvents
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Forward
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op)
local notation "P" => stockLaw rows (n+1)
local notation "L" => Hybrid.localCost t d bits rows os
local notation "C" => Hybrid.shared t d bits rows os
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))

local notation "E" => residual t d bits rows os
variable {p q : ℕ}

theorem saved (hd : 42 ≤ d) :
    E - C = L - paid t d bits rows os := by
  have hh := partition t d bits rows os
  rw [Hybrid.identity t d bits rows hd] at hh
  linarith only [hh]

theorem bracket (H : Hybrid.Budget d p q) :
    C ≤ E ∧ E ≤ F ∧ F ≤ E + Hybrid.estimate p q (Hybrid.pairs os) os.length := by
  have hp := paid_le t d bits rows os H.low
  have he := partition t d bits rows os
  have nn : 0 ≤ paid t d bits rows os := measureReal_nonneg
  have hh := Hybrid.identity t d bits rows H.low os
  have hq := (Hybrid.local_bound t d bits rows os H).2
  constructor
  · linarith only [hp,he,hh]
  constructor <;> linarith only [he,nn,hp,hq]

theorem rank :
    E ≤ (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) := by
  refine measureReal_mono ?_
  intro a h hh
  let k : Response.Fixed := (a.1,a.2.2.1,a.2.2.2.2)
  refine h.2 (complete t d k (Hybrid.source bits) (Circuit.inputs bits a.1 a.2.1) os a.2.2.2.1 ?_)
  rw [free,history]
  exact hh

theorem bound (H : Hybrid.Budget d p q) {x : ℝ}
    (h : (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) ≤ x) :
    F ≤ x + Hybrid.estimate p q (Hybrid.pairs os) os.length :=
  (bracket t d bits rows os H).2.2.trans (add_le_add ((rank t d bits rows os).trans h) le_rfl)

theorem joint (H : Hybrid.Budget d p q) {x : ℝ}
    (h : (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) ≤ os.length * x) :
    F ≤ os.length * (x + 1/2^p) := by
  rw [mul_add]
  exact (bound t d bits rows os H h).trans
    (add_le_add le_rfl (Hybrid.estimate_le H.finer _ _ (Hybrid.pairs_le _)))

theorem small (H : Hybrid.Budget d p q) (hg : (Cone.distinct n os).length ≤ 1356) :
    F ≤ (Cone.distinct n os).length * (1/2^57 + 1/2^p) := by
  refine (measureReal_mono (Profile.compact bits t H.low os)).trans ?_
  exact joint t d bits rows _ H (Slope.rank_bound bits rows t _ (Chronology.distinct n os) hg)

theorem fixed (H : Hybrid.Budget d p q) (hp : 58 ≤ p)
    (hg : (Cone.distinct n os).length ≤ 1356) : F ≤ 1/2^46 := by
  have hn : ((Cone.distinct n os).length:ℝ) ≤ 1356 := by exact_mod_cast hg
  refine (small t d bits rows os H hg).trans ?_
  have he : (1:ℝ)/2^p ≤ 1/2^58 := by gcongr;norm_num
  exact (mul_le_mul hn (add_le_add le_rfl he) (by positivity) (by positivity)).trans
    (by norm_num)
end Circuit.Forward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
