module
public import FormalProof4FHE.TFHE.PBSChordPrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chord
open Triple.Dormant Transcript Harmonic
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool)
variable (rows : RowLaws stock) (os : List Op)
variable {p q : ℕ}
local notation "M" => List.length (Cone.distinct n os)
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))

def exception (p : ℕ) (a : Hybrid.Base n) (bs : List Op) :=
  let f := Hybrid.input bits a
  𝔼 u, flag (¬ready (Logged.plan t a.1 f bs (Logged.sample t a.1 f bs u)) p)

/-- Only comparison masks are used in this probability. No table
condition or assumptions about accumulated noise enter the test. -/
def rare (p : ℕ) :=
  Hybrid.mean rows fun a : Hybrid.Base n => exception t bits p a (Cone.distinct n os).reverse

theorem missing_le (a : Hybrid.Base n) :
    Logged.missing t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os
      (Logged.tolerance os.length p) ≤ exception t bits p a os.reverse := by
  refine Finset.expect_le_expect fun u _ => ?_
  let y := Logged.sample t a.1 (Hybrid.input bits a) os.reverse u
  let cs := Logged.plan t a.1 (Hybrid.input bits a) os.reverse y
  by_cases hh : ready cs p
  · have hc := range (Logged.setup a.1) (Logged.errors a.1) cs y p hh
    rw [show Logged.tolerance os.reverse.length p = Logged.tolerance os.length p by simp] at hc
    refine le_trans (le_of_eq (flag_false ?_)) (flag_nonneg _)
    exact fun h => h.2 hc
  rw [flag_true hh]
  unfold flag
  split <;> norm_num

theorem unpaid_le : Logged.unpaid t d bits rows os p ≤ rare t bits rows os p := by
  unfold Logged.unpaid Logged.remainder rare
  refine Hybrid.mean_le rows fun a => ?_
  exact missing_le t d bits (Cone.distinct n os) a

theorem compact (H : Hybrid.Budget d (p+1) q) :
    F ≤ rare t bits rows os p + M * (1/2^p) :=
  (Logged.compact t d bits rows os H).trans
    (add_le_add (unpaid_le t d bits rows os) le_rfl)

theorem downgrade (H : Hybrid.Budget d p q) (hp : 42 ≤ p) :
    Hybrid.Budget d (41+1) q := by
  refine ⟨H.low,hp.trans H.finer,?_⟩
  intro t n bits rows os o
  refine (H.enough t bits rows os o).trans ?_
  split
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hp)
  exact le_rfl
end Circuit.Chord
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
