module
public import FormalProof4FHE.TFHE.PBSRouteAny
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Route
open Double Triple.Dormant Fiber Slide Coupled

set_option exponentiation.threshold 1024
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
variable {d c : ℕ}

open Circuit.Radius (missed outputFailure)

theorem improves (os : List Op) (h : Radius.accepts n os) :
    accepts (score n) 847 os ∧ total (score n) os ≤ Radius.total n os := by
  induction os with
  | nil => exact ⟨trivial,le_rfl⟩
  | cons o os ih =>
    have hu := includes os o h.2
    have hl := hu.trans h.2.1
    refine ⟨⟨(ih h.1).1,hl⟩,?_⟩
    have hx := h.2
    have he : score n os o < 4096 := by omega
    rw [total,Radius.total]
    apply Nat.add_le_add (ih h.1).2
    simp only [charge,Radius.cost,he,hx,↓reduceIte]
    exact hu

theorem smaller (os : List Op) (v : Batch (n+1)) (h : firstOpen bits t (score n) d v os) :
    Radius.openCase bits t d v os := by
  induction os with
  | nil => exact h
  | cons o os ih =>
    rcases h with hp|⟨hc,hp,hf,ht⟩
    · exact .inl (ih hp)
    refine .inr ⟨fun he => ?_,hp,hf,ht⟩
    have hl := (includes os o he).trans he.1
    omega

theorem local55 {f : Score} (hs : Sound n 55 84 f) (os : List Op) (o : Op) (h : f os o ≤ 875) :
    (stockLaw rows (n+1)).real (Set.ofPred (fault 55 bits t os o)) ≤ 1/2^40 := by
  have hk : (stockLaw rows (n+1)).real {w | exceptional w.1} ≤ 1/2^44 + 1/2^630 := by
    have he : HasLaw Prod.fst (uniform Secret) (stockLaw rows (n+1)) := measurePreserving_fst.hasLaw
    rw [he.measureReal_eq (p := exceptional) ((Set.to_countable _).measurableSet)]
    exact secret_bound rows
  have hh := hs bits rows t os o (by omega)
  have hl : (f os o:ℝ) ≤ 875 := by exact_mod_cast h
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk hh).trans ?_))
  · exact fun v hv => or_iff_not_imp_left.mpr fun he => ⟨he,hv⟩
  rw [Nat.cast_ofNat]
  linarith

theorem used55 {f : Score} (hs : Sound n 55 84 f) (os : List Op)
    (ha : accepts f 875 os) :
    (stockLaw rows (n+1)).real {v | missed bits t 55 v os} ≤ os.length * (1/2^40) := by
  cases os with
  | nil => simp [Radius.missed]
  | cons o os =>
    have hl : (1:ℝ) ≤ (o::os).length := by simp
    have hc : (total f (o::os):ℝ) ≤ ((o::os).length:ℝ)*875 :=
      by exact_mod_cast total_le f 875 _ ha
    refine (certified bits rows t f (by decide) (by decide) rate55 hs 875 (by decide) _ ha).trans ?_
    rw [price,Nat.cast_ofNat]
    linarith

theorem single {f : Score} (hs : Sound n 55 84 f) (os : List Op) (ha : accepts f 4095 os)
    (hn : total f os + os.length * 84 ≤ 959) :
    (stockLaw rows (n+1)).real (Set.ofPred (outputFailure bits t os)) ≤ 1/2^40 := by
  have hl : ((total f os:ℝ) + (os.length:ℝ)*84) ≤ 959 := by exact_mod_cast hn
  refine (measureReal_mono fun v hv => Radius.output_missed bits t _ v hv).trans
    ((certified bits rows t f (by decide) (by decide) rate55 hs 4095 (by decide) _ ha).trans ?_)
  rw [price,Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α := ℝ) (total f os)]

end Circuit.Route
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
