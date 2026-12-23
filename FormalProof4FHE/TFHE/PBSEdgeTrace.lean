module
public import FormalProof4FHE.TFHE.PBSEdgeFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
variable (s : Setup stock) (t : Twiddles) (r : RowWords)
  (i j : Fin 2048) (v : Vector)

variable (u : Vector) (R : RingTape)
local notation "A" => refTrial s t r u i
local notation "B" => refTrial s t r v j

theorem one_step (he : identical A B R stock.n)
    (h : ¬Coincide.periodic B R) (k : RoundIdx) :
    (θ u k - θ v k) % 2048 = 0 ∨ (first v k ∧ (θ u k + θ v k) % 2048 = 0) := by
  by_cases hl : earlier v k
  · have hr : identical B A R stock.n := fun l h z => (he l h z).symm
    have hx := Coincide.after B A R hr (common_ref _ _ _ _ _ _ _).key h k
      ((has_started s t r v j k).mpr hl)
    rw [angle_ref,angle_ref] at hx
    have hb : |θ v k - θ u k| ≤ 2048 := by
      have h₁ := (v k).isLt
      have h₂ := (u k).isLt
      norm_num [θ,nearest,halfStep,abs_le]
      omega
    have := hx hb
    left
    omega
  have hq := mt (has_started s t r v j k).mp hl
  have hp := mt (Coincide.live A B R he _ k.isLt.le).mp hq
  have hd := he k k.isLt
  rw [(A).before R _ k.isLt.le hp,(B).before R _ k.isLt.le hq] at hd
  have ht := alternatives A B k hd
  rw [angle_ref,angle_ref] at ht
  rcases ht with e|e
  · exact Or.inl e
  exact or_iff_not_imp_left.mpr fun hn => ⟨⟨hl,by omega⟩,e⟩

open scoped Classical in
def target (v : Vector) (sign : Bool) (k : RoundIdx) :=
  if sign ∧ first v k then - θ v k else θ v k

def compatible (v u : Vector) := ∃ a : Bool, Signed.tracks (target v a) u

theorem two (he : identical A B R stock.n)
    (h : ¬Coincide.periodic B R) : compatible v u := by
  by_cases hn : ∃ m, (θ u m - θ v m)%2048 ≠ 0
  · obtain ⟨m,hm⟩ := hn
    obtain ⟨hf,hh⟩ := (one_step s t r i j v u R he h m).resolve_left hm
    refine ⟨true,fun k => ?_⟩
    change (θ u k - target v true k) % 2048 = 0
    by_cases hk : first v k
    · have ek := unique hk hf
      rw [ek,target,ite_eq_left ⟨rfl,hf⟩,sub_neg_eq_add]
      exact hh
    rw [target,ite_eq_right (fun q => hk q.2)]
    exact (one_step s t r i j v u R he h k).resolve_right fun hx => hk hx.1
  refine ⟨false,fun k => ?_⟩
  change (θ u k - target v false k) % 2048 = 0
  simp only [target,Bool.false_eq_true,false_and,ite_false]
  exact not_not.mp fun h => hn ⟨k,h⟩
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
