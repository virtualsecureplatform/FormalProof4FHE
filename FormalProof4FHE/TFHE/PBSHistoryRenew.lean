module
public import FormalProof4FHE.TFHE.PBSHistoryBR
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool) (W : SwitchMasks)
local notation "S" => withRing s R

def misses :=
  inside s (run S t r W a) i ∧ inside s (run S t r W b) j ∧
    ¬ inside s (run S t r W (.gate a b)) (Gate.nand.truth i j)

theorem addr_eq (hk : FitsKey joint s) (x : Tape stock) (hx : x none = 0) (hr : raw x = r) :
    (current s t r a b R W).addr =
      (program s t R W hk (query S t r a b W)).noise.addr x := by
  unfold current trial
  rw [← hr,raw_eq x hx]
  exact rfl

theorem outside (hk : FitsKey joint s) (h : misses s t R r a b i j W)
    (hs : ¬ largeSwitch S t r a b W)
    (hn : ¬ Near i j (current s t r a b R W).addr.index) :
    exceeds s (query S t r a b W) margin r ∨
    (mid s (observed S t r a b W) ∧ exceeds s (query S t r a b W) (Wide.budget stock) r) := by
  let m := program s t R W hk (query S t r a b W)
  have hi : Within (Native.phase s (query S t r a b W)) (Gate.nand.center i j) (2/42) := by
    have he := Native.gate_margin (d := 42) .nand h.1 h.2.1
    rw [show Gate.nand.weight = 2 by rfl,Nat.cast_ofNat,Nat.cast_ofNat] at he
    exact he
  by_cases hm : mid s (observed S t r a b W)
  · refine Or.inr ⟨hm,fun x hx hr => le_of_not_gt fun he => hn ?_⟩
    have ht : |∑ u, (current s t r a b R W).addr.term u| ≤ 1200/65536 := not_not.mp hs
    rw [addr_eq s t R r a b W hk x hx hr] at ht ⊢
    exact address_near _ _ (m.toLookup admissible) admissible x hi he ht
  refine Or.inl (fun x hx hr => le_of_not_gt fun he => hn ?_)
  have ht : |∑ u, (current s t r a b R W).addr.term u| ≤ 816/65536 :=
    low_mid S t r (query S t r a b W) W hm
  rw [addr_eq s t R r a b W hk x hx hr] at ht ⊢
  refine address_mid _ _ (m.toLookup admissible) admissible x hi ?_ ht
  unfold margin at he
  push_cast at he
  exact he

theorem rotate (hk : FitsKey joint s) (ha : ActiveKey s) (h : misses s t R r a b i j W)
    (hf : Free (record S t r a b W)) (hg : ¬ issue (current s t r a b R W) R)
    (hn : Near i j (current s t r a b R W).addr.index) :
    rotation s t R r a b i j W := by
  refine ⟨hf,hn,?_,?_⟩
  · rintro (hm|hc)
    · exact hg (Or.inr (Or.inl hm))
    · obtain ⟨u,hu⟩ := ha
      exact hg (Or.inr (Or.inr ⟨⟨u,hu⟩,hc⟩))
  intro x hx hr
  apply le_of_not_gt
  intro hb
  have hd := lt_of_not_ge fun he => hg (Or.inl he)
  rw [addr_eq s t R r a b W hk x hx hr] at hn
  have hp : current s t r a b R W = trial S t (raw x) (query S t r a b W) W := by rw [hr]; rfl
  rw [hp] at hb hd
  rw [← actual_sum _ _ x hx _ _ hk] at hb
  rw [score_eq _ _ _ _ x hx _ hk] at hd
  let m := program s t R W hk (query S t r a b W)
  have hw := output_near _ _ (m.toLookup admissible) admissible x hn hb hd
  apply h.2.2
  have hc (c : Cipher) : (readPhase s c).val ≡ Native.phase s c [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  unfold inside
  apply (Native.close_congr (hc _)).mp
  have he : readPhase s (run S t r W (.gate a b)) = (m.toLookup admissible).word x := by
    have ht := output_eq s t R W x hx (run S t r W a) (run S t r W b) hk
    rw [hr] at ht
    exact ht
  rw [he,Nat.cast_ofNat]
  exact hw

variable (reuse : Bool)
local notation "B" => second reuse a b

def tested := Free (record S t r a B W) ∧ allowed s t R r a b reuse W

theorem classify (hk : FitsKey joint s) (ha : ActiveKey s)
    (h : misses s t R r a B i j W) (ht : tested s t R r a b W reuse) :
    (Free (record S t r a B W) ∧ rounding s t r a B R W) ∨
      tails s t R r a b i j reuse W := by
  by_cases hr : rounding s t r a B R W
  · exact Or.inl ⟨ht.1,hr⟩
  obtain ⟨hs,hg⟩ := not_or.mp hr
  right
  by_cases hn : Near i j (current s t r a B R W).addr.index
  · exact Or.inl (rotate s t R r a B i j W hk ha h ht.1 hg hn)
  rcases outside s t R r a B i j W hk h hs hn with hq | ⟨hm,hq⟩
  · exact Or.inr (Or.inl ⟨ht.2,hq⟩)
  exact Or.inr (Or.inr ⟨ht.1,hm,ht.2,hq⟩)

abbrev Sample := RingTape × Point
variable (rows : RowLaws stock)
def law := (uniform RingTape).prod (dist rows)
instance prob : IsProbabilityMeasure (law rows) := by unfold law; infer_instance

theorem rounding_free (hk : FitsKey joint s) :
    (law rows).real {w | Free (record (withRing s w.1) t w.2.2 a b w.2.1) ∧
      rounding s t w.2.2 a b w.1 w.2.1} ≤ 5121/2^53 := by
  have hp := measurePreserving_prodAssoc (uniform RingTape) (uniform SwitchMasks) (rowDist rows)
  let f := fun w : Sample => Free (record (withRing s w.1) t w.2.2 a b w.2.1) ∧
      rounding s t w.2.2 a b w.1 w.2.1
  unfold law dist
  rw [← hp.hasLaw.measureReal_eq (p := f) ((Set.to_countable _).measurableSet)]
  rw [← uniform_prod]
  have hs : MeasurePreserving Prod.swap ((rowDist rows).prod (uniform (RingTape × SwitchMasks)))
      ((uniform (RingTape × SwitchMasks)).prod (rowDist rows)) := Measure.measurePreserving_swap
  rw [← hs.hasLaw.measureReal_eq (p := fun w => f (MeasurableEquiv.prodAssoc w))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by norm_num)
  intro x
  rw [uniform_mean,← Finset.univ_product_univ,Finset.expect_product]
  have h₁ := Finset.expect_le Finset.univ_nonempty fun U _ => Direct.signed (withRing s U) t x a b
  refine le_trans ?_ ((add_le_add h₁ (Direct.gadget s t x a b hk)).trans (by norm_num))
  simp only [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro U _
  apply Finset.expect_le_expect
  intro V _
  apply flag_union
  rintro ⟨hh,hs|hg⟩
  · exact Or.inl ⟨hh,hs⟩
  exact Or.inr ⟨not_not.mpr hh,hg⟩

def paid (w : Sample) :=
  misses s t w.1 w.2.2 a B i j w.2.1 ∧ tested s t w.1 w.2.2 a b w.2.1 reuse

theorem local_bound (hk : FitsKey joint s) (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (paid s t a b i j reuse)) ≤ 6303/2^53 := by
  have ht : (law rows).real {w | tails s t w.1 w.2.2 a b i j reuse w.2.1} ≤ 1182/2^53 := by
    apply Gates.average _ _ (by norm_num)
    exact fun U => tails_bound s t U a b i j rows reuse
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (rounding_free s t a B rows hk) ht).trans (by norm_num)))
  exact fun w h => classify s t w.1 w.2.2 a b i j w.2.1 reuse hk ha h.1 h.2
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
