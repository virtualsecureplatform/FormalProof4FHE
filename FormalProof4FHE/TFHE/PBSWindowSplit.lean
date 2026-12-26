module
public import FormalProof4FHE.TFHE.PBSWindowRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Window
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ ν

def fromState (d i j : ℕ) (k : Key) (x : Inputs 1) :=
  live t b d i k x ∧ Backward.danger t d j k (state t b i k x)

theorem after (hd : 42 ≤ d) (k : Key) (x : Inputs 1) (i j : ℕ) :
    lost t b d (i+j) k x ↔ lost t b d i k x ∨ fromState t b d i j k x := by
  constructor
  · rintro ⟨ha,u,hu,hf⟩
    refine or_iff_not_imp_left.mpr fun h => ?_
    have hs : ∀ m ≤ i, good t b d k x m := fun m hm => by
      by_contra hn
      exact h ⟨ha,m,hm,hn⟩
    have hlt : i < u := lt_of_not_ge fun h' => hf (hs u h')
    exact ⟨⟨ha,hs⟩,(Backward.exact_path t b hd k x ha i j (hs _ le_rfl)).mpr ⟨u,hlt,hu,hf⟩⟩
  rintro (⟨ha,u,hu,hf⟩ | ⟨⟨ha,hs⟩,hn⟩)
  · exact ⟨ha,u,by omega,hf⟩
  obtain ⟨u,_,hu,hf⟩ := (Backward.exact_path t b hd k x ha i j (hs _ le_rfl)).mp hn
  exact ⟨ha,u,hu,hf⟩

def fromMass (d i j : ℕ) := (λ₀).real {w | fromState t b d i j w.1 w.2}

theorem add (hd : 42 ≤ d) (i j : ℕ) :
    risk rows t b d (i+j) = risk rows t b d i + fromMass rows t b d i j := by
  have hh : {w : Key × Inputs 1 | lost t b d (i+j) w.1 w.2} =
      {w | lost t b d i w.1 w.2} ∪ {w | fromState t b d i j w.1 w.2} :=
    Set.ext (fun _ => after t b hd _ _ i j)
  have hdj : Disjoint {w : Key × Inputs 1 | lost t b d i w.1 w.2}
      {w | fromState t b d i j w.1 w.2} := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,u,hu,hf⟩ ⟨⟨_,hs⟩,_⟩
    exact hf (hs u hu)
  rw [risk,hh,measureReal_union hdj ((Set.to_countable _).measurableSet)]
  rfl
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
