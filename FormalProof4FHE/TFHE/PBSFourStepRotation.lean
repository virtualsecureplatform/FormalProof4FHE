module
public import FormalProof4FHE.TFHE.PBSFourStepPair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

section

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool) (W : SwitchMasks)
local notation "S" => withRing s R

theorem same (d : ℕ) {u v : Vector} (h : Stride.Same u v) :
    flag (Coupled.possible s t R r i j u d) = flag (Coupled.possible s t R r i j v d) := by
  apply congrArg flag
  apply propext
  apply exists_congr
  intro k
  rw [Stride.offsets_same s i j k h]
  obtain ⟨_,hs,_,hb⟩ := Stride.trace_same s t r R (offsets i j s v k) h
  simp only [Coupled.extreme,Coupled.large,hs,hb]

def event (d : ℕ) : Prop :=
  Stride.Shiftable (record S t r a b W) ∧ inWindow s t R r a b i j W ∧
    Coupled.large d (current s t r a b R W) R r

theorem transfer (d : ℕ) :
    (𝔼 W, flag (event s t R r a b i j W d)) ≤
    𝔼 v, flag (Coupled.possible s t R r i j v d) := by
  refine le_trans ?_ (Stride.dominate S t r a b
    (fun v => flag (Coupled.possible s t R r i j v d)) (fun _ => flag_nonneg _) (fun _ _ h => same s t R r i j d h))
  apply Finset.expect_le_expect
  intro V _
  by_cases hf : Stride.Shiftable (record S t r a b V)
  · rw [flag_true hf,one_mul]
    apply Dormant.monoFlag
    rintro ⟨_,hn,he⟩
    have hp := realized s t r a b R V
    obtain ⟨k,hk⟩ := near_cell s t r i j hp hn
    let v := observed S t r a b V
    let c := offsets i j s v k
    have hc : cell (current s t r a b R V) = cell (reference s v c (keyErrors r) t) :=
      hk.trans (pilot_cell s v c (keyErrors r) t rfl).symm
    exact ⟨k,Coupled.preserve s t v hp (ref_repr s t r v c) hc d R he⟩
  rw [flag_false hf,zero_mul,flag_false (fun h => hf h.1)]

end

section
variable (q : Coupled.Certificate) (s : Setup stock) (t : Twiddles) (a b : Tree) (i j : Bool)
  (rows : RowLaws stock)
theorem selected_bound (R : RingTape) :
    (dist rows).real {p | event s t R p.2 a b i j p.1 q.limits.d} ≤
      𝔼 v, (rowDist rows).real {r | Coupled.possible s t R r i j v q.limits.d} := by
  rw [← Coupled.mean_left (rowDist rows) (fun v r => Coupled.possible s t R r i j v q.limits.d)]
  exact compare_draw (rowDist rows)
    (fun p : Point => event s t R p.2 a b i j p.1 q.limits.d)
    (fun p : Vector × RowWords => Coupled.possible s t R p.2 i j p.1 q.limits.d)
    (fun r => transfer s t R r a b i j q.limits.d)

theorem rotation_bound (hq : Coupled.accepts q) (hl : FitsKey q.limits s) (ha : ActiveKey s) :
    (law rows).real {p | event s t p.1 p.2.2 a b i j p.2.1 q.limits.d} ≤
      511*(2/2^q.bits + 9/2^63) := by
  rw [law,Coupled.mean_left (dist rows) (fun R p => event s t R p.2 a b i j p.1 q.limits.d)]
  refine (Finset.expect_le_expect fun R _ => selected_bound q s t a b i j rows R).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v _ => Coupled.possible_bound q s t i j rows hq hl ha v

end

end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
