module
public import FormalProof4FHE.TFHE.PBSCoupledOutput
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool) (W : SwitchMasks)
local notation "S" => withRing s R

theorem rotate (d : ℕ) (hk : FitsKey joint s) (h : Aggregate.misses s t R r a b i j W d)
    (hn : Near i j (current s t r a b R W).addr.index) :
    large d (current s t r a b R W) R r := by
  intro x hx hr
  apply le_of_not_gt
  intro hb
  rw [addr_eq s t R r a b W hk x hx hr] at hn
  have hp : current s t r a b R W = trial S t (raw x) (query S t r a b W) W := by rw [hr]; rfl
  rw [hp] at hb
  rw [← actual_sum _ _ x hx _ _ hk] at hb
  rw [score_eq _ _ _ _ x hx _ hk] at hb
  let m := program s t R W hk (query S t r a b W)
  have hw := Coupled.output_at d _ _ (m.toLookup admissible) admissible x hn hb
  apply h.2.2
  have hc (c : Cipher) : (readPhase s c).val ≡ Native.phase s c [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  unfold Aggregate.close
  apply (Native.close_congr (hc _)).mp
  have he : readPhase s (run S t r W (.gate a b)) = (m.toLookup admissible).word x := by
    have ht := output_eq s t R W x hx (run S t r W a) (run S t r W b) hk
    rw [hr] at ht
    exact ht
  rw [he]
  exact hw



def possible (v : Vector) (d : ℕ) : Prop :=
  ∃ k, extreme s t v (offsets i j s v k) d R r

def event (d : ℕ) : Prop :=
  Free (record S t r a b W) ∧ inWindow s t R r a b i j W ∧
    large d (current s t r a b R W) R r

theorem shift (d : ℕ) :
    (𝔼 W, flag (event s t R r a b i j W d)) ≤
    𝔼 v, flag (possible s t R r i j v d) := by
  refine le_trans ?_ (dominate S t r a b
    (fun v => flag (possible s t R r i j v d)) (fun _ => flag_nonneg _))
  apply Finset.expect_le_expect
  intro V _
  by_cases hf : Free (record S t r a b V)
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

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
