module
public import FormalProof4FHE.TFHE.PBSPairedArms
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
open Merge (Key state intended)
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool)
   (m n : ℕ) (d : ℕ)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ (Measure.prod ν ν)

theorem joint {a e u l r : ℝ} (hd : 42 ≤ d) (hp : pays d a e u)
    (ha : Merge.moment μ ν (fun _ _ => True) (state t b m) ≤ a)
    (he : Merge.moment μ ν (fun _ _ => True) (state t c n) ≤ e)
    (hl : (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (m+1)))) ≤ l)
    (hr : (stockLaw rows 1).real (Set.ofPred (Tilt.failure c t d (chain (n+1)))) ≤ r) :
    (λ₀).real (Set.ofPred (failure t b c m n d)) ≤ l + (r + (1/2^630 + u)) := by
  have hx : HasLaw (fun w : Edge.Runs => Merge.plug (w.1,w.2.1)) (stockLaw rows 1) λ₀ :=
    ((Merge.regroup rows 1).comp ((MeasurePreserving.id μ).prod measurePreserving_fst)).hasLaw
  have hy : HasLaw (fun w : Edge.Runs => Merge.plug (w.1,w.2.2)) (stockLaw rows 1) λ₀ :=
    ((Merge.regroup rows 1).comp ((MeasurePreserving.id μ).prod measurePreserving_snd)).hasLaw
  have hk : HasLaw (fun w : Edge.Runs => w.1.1) (uniform Secret) λ₀ :=
    (measurePreserving_fst.comp measurePreserving_fst).hasLaw
  have hi : (λ₀).real (Set.ofPred (incident t b c m n d)) ≤ u :=
    apply_join μ ν ν _ _ _ _ rows t _ _ id (MeasurePreserving.id _).hasLaw hp ha he
  have h1 := (hx.measureReal_eq (p := Tilt.failure b t d (chain (m+1)))
    ((Set.to_countable _).measurableSet)).le.trans hl
  have h2 := (hy.measureReal_eq (p := Tilt.failure c t d (chain (n+1)))
    ((Set.to_countable _).measurableSet)).le.trans hr
  have h3 := (hk.measureReal_eq (p := fun a => ¬ActiveKey (secret a))
    ((Set.to_countable _).measurableSet)).le.trans (Precise.inactive rows)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add h1 ((measureReal_union_le _ _).trans
      (add_le_add h2 ((measureReal_union_le _ _).trans (add_le_add h3 hi))))))
  exact fun w h => witness t b c m n d hd w h
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
