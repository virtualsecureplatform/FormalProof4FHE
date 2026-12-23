module
public import FormalProof4FHE.TFHE.PBSLeafTaper
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Leaf
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph)
variable {n : ℕ} (t : Twiddles) (d : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op)
local notation "G" => List.toFinset (graph n os)
local notation "D" => Cone.distinct n os
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
variable {p q k e a m : ℕ}

theorem opening (h : Padded.fits k e a m) : startPrice k (k*(1/2^e)) := by
  intro s hs hc ρ _ _ v hv
  exact (Padded.price s h hs hc v hv).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))

theorem estimate (h : (graph n os).Nodup) (hc : Padded.fits k e a m)
    (ht : tapered G k) (hn : os.length ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (Fiber.broke bits t os)) ≤
      k*(1/2^e) + balance os.length := by
  have he : (G).card = os.length := by
    rw [List.toFinset_card_of_nodup h,Chronology.graph_length]
  have hh : 0 ≤ balance os.length := Parity.charge_nonneg _
  refine rank t bits rows os h (by positivity) ?_
  rw [←he]
  exact total G k (by positivity) (opening hc)
    (fun p hp => (Chronology.graph_ok n os p (List.mem_toFinset.mp hp)).1) ht (he.trans_le hn)

theorem charge (H : Hybrid.Budget d p q) (h : (graph n os).Nodup) (hc : Padded.fits k e a m)
    (ht : tapered G k) (hn : os.length ≤ 5517) :
    F ≤ k*(1/2^e) + balance os.length + os.length*(1/2^p) :=
  (Forward.bound t d bits rows os H (estimate t bits rows os h hc ht hn)).trans
    (add_le_add le_rfl (Hybrid.estimate_le H.finer _ _ (Hybrid.pairs_le os)))

def bill (g k e p : ℕ) : ℚ :=
  k*(1/2^e) + 209/28*(2^40*(181/209)^(5516-(g-1))) + g*(1/2^p)

theorem check {g : ℕ} {b : ℚ} (H : Hybrid.Budget d p q) (h : (graph n os).Nodup)
    (hc : Padded.fits k e a m) (ht : tapered G k) (hn : os.length ≤ g)
    (hg : g ≤ 5517) (hx : bill g k e p ≤ b) : F ≤ b := by
  have hr := (Rat.cast_le (K := ℝ)).mpr hx
  unfold bill at hr
  push_cast at hr
  refine (charge t d bits rows os H h hc ht (hn.trans hg)).trans ?_
  exact (add_le_add (add_le_add le_rfl (monotone hn))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))).trans hr

set_option exponentiation.threshold 8192
set_option maxRecDepth 20000

theorem once55 (h : (graph n os).Nodup) (ht : tapered G 1356) (hn : os.length ≤ 5117) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ 1/2^40 := by
  have hh := check t 55 bits rows os (b := 1/2^40) Hybrid.budget55 h
    (by decide : Padded.fits 1356 68 0 9) ht hn (by decide) (by decide +kernel)
  push_cast at hh
  exact hh

theorem through55 (h : (graph n os).Nodup) (ht : tapered G 1356) (hn : os.length ≤ 5176) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ os.length * (1/2^40) := by
  by_cases hs : os.length ≤ 1356
  · have hh := Padded.short t 55 bits rows os Hybrid.budget55 ((Chronology.size _ _).trans hs)
    exact hh.trans (mul_le_mul (Nat.cast_le.mpr (Chronology.size n os))
      (by norm_num) (by positivity) (by positivity))
  by_cases hx : os.length ≤ 5117
  · refine (once55 t bits rows os h ht hx).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ os.length))
  have hh := check t 55 bits rows os (b := 4508/2^40) Hybrid.budget55 h
    (by decide : Padded.fits 1356 68 0 9) ht hn (by decide) (by decide +kernel)
  push_cast at hh
  rw [mul_one_div]
  exact hh.trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 4508 ≤ os.length))
    (by positivity))
end Circuit.Leaf
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
