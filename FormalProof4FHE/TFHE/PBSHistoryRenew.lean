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

theorem outside_inputs (hk : FitsKey joint s) (h : inside s (run S t r W a) i ∧
    inside s (run S t r W b) j)
    (hs : ¬ largeSwitch S t r a b W)
    (hn : ¬ Near i j (current s t r a b R W).addr.index) :
    exceeds s (query S t r a b W) margin r ∨
    (mid s (observed S t r a b W) ∧ exceeds s (query S t r a b W) (Wide.budget stock) r) := by
  let m := program s t R W hk (query S t r a b W)
  have hi : Within (Native.phase s (query S t r a b W)) (Gate.nand.center i j) (2/42) := by
    have he := Native.gate_margin (d := 42) .nand h.1 h.2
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

theorem outside (hk : FitsKey joint s) (h : misses s t R r a b i j W)
    (hs : ¬ largeSwitch S t r a b W)
    (hn : ¬ Near i j (current s t r a b R W).addr.index) :
    exceeds s (query S t r a b W) margin r ∨
    (mid s (observed S t r a b W) ∧ exceeds s (query S t r a b W) (Wide.budget stock) r) := by
  exact outside_inputs s t R r a b i j W hk ⟨h.1,h.2.1⟩ hs hn

theorem rotate (hk : FitsKey joint s) (ha : ActiveKey s) (h : misses s t R r a b i j W)
    (hg : ¬ issue (current s t r a b R W) R)
    (hn : Near i j (current s t r a b R W).addr.index) :
    rotationBody s t R r a b i j W := by
  refine ⟨hn,?_,?_⟩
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

/-- Only the in-window branch needs a gadget estimate. -/
def inWindow := Near i j (current s t r a b R W).addr.index

def roundingHere :=
  largeSwitch S t r a b W ∨ (inWindow s t R r a b i j W ∧ issue (current s t r a b R W) R)

def tested :=
  (Free (record S t r a B W) ∧
    (inWindow s t R r a B i j W ∨ allowed s t R r a b reuse W)) ∨
  (allowed s t R r a b reuse W ∧ ¬ inWindow s t R r a B i j W ∧
    ¬ mid s (observed S t r a B W))

theorem classify (hk : FitsKey joint s) (ha : ActiveKey s)
    (h : misses s t R r a B i j W) (ht : tested s t R r a b i j W reuse) :
    (Free (record S t r a B W) ∧ roundingHere s t R r a B i j W) ∨
      tails s t R r a b i j reuse W := by
  rcases ht with ⟨hf,ht⟩|⟨hu,hn,hm⟩
  · by_cases hr : roundingHere s t R r a B i j W
    · exact Or.inl ⟨hf,hr⟩
    obtain ⟨hs,hg⟩ := not_or.mp hr
    right
    by_cases hn : inWindow s t R r a B i j W
    · exact Or.inl ⟨hf,rotate s t R r a B i j W hk ha h (fun he => hg ⟨hn,he⟩) hn⟩
    have hu := ht.resolve_left hn
    rcases outside s t R r a B i j W hk h hs hn with hq | ⟨hm,hq⟩
    · exact Or.inr (Or.inl ⟨hu,hq⟩)
    exact Or.inr (Or.inr ⟨hf,hm,hu,hq⟩)
  have hs : ¬ largeSwitch S t r a B W := by
    have he := low_mid S t r (query S t r a B W) W hm
    exact not_not.mpr (he.trans (by norm_num))
  exact Or.inr (Or.inr (Or.inl ⟨hu,(outside s t R r a B i j W hk h hs hn).resolve_right
    (fun he => hm he.1)⟩))

def possibleNear (v : Vector) (U : RingTape) :=
  ∃ k, possible s t r v (offsets i j s v k) U

theorem near_bound (v : Vector) :
    (𝔼 U, flag (possibleNear s t r i j v U)) ≤ 2555/2^54 := by
  let P := fun (k : Fin 511) U => possible s t r v (offsets i j s v k) U
  refine le_trans (b := 𝔼 U, ∑ k, flag (P k U)) ?_ ?_
  · apply Finset.expect_le_expect
    intro U _
    by_cases h : possibleNear s t r i j v U
    · rw [flag_true h]
      obtain ⟨k,hk⟩ := h
      exact (flag_true hk).symm.le.trans (Finset.single_le_sum
        (f := fun z => flag (P z U)) (fun _ _ => flag_nonneg _) (Finset.mem_univ k))
    rw [flag_false h]
    exact Finset.sum_nonneg fun _ _ => flag_nonneg _
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun z _ => possible_bound s t r v (offsets i j s v z))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem gadget_here (hk : FitsKey joint s) :
    (𝔼 U, 𝔼 V, flag (Free (record (withRing s U) t r a b V) ∧
      inWindow s t U r a b i j V ∧ issue (current s t r a b U V) U)) ≤ 2555/2^54 := by
  refine le_trans (b := 𝔼 U, 𝔼 v, flag (possibleNear s t r i j v U)) ?_ ?_
  · apply Finset.expect_le_expect
    intro U _
    refine le_trans ?_ (dominate (withRing s U) t r a b
      (fun v => flag (possibleNear s t r i j v U)) (fun _ => flag_nonneg _))
    apply Finset.expect_le_expect
    intro V _
    by_cases hf : Free (record (withRing s U) t r a b V)
    · rw [flag_true hf,one_mul]
      apply Dormant.monoFlag
      rintro ⟨_,hn,hg⟩
      have hp := realized s t r a b U V
      obtain ⟨k,he⟩ := near_cell s t r i j hp hn
      exact ⟨k,_,hp,⟨hk.low,hk.high⟩,he,hg⟩
    rw [flag_false hf,zero_mul,flag_false (fun h => hf h.1)]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun v _ => near_bound s t r i j v

abbrev Sample := RingTape × Point
variable (rows : RowLaws stock)
def law := (uniform RingTape).prod (dist rows)
instance prob : IsProbabilityMeasure (law rows) := by unfold law; infer_instance

theorem rounding_free (hk : FitsKey joint s) :
    (law rows).real {w | Free (record (withRing s w.1) t w.2.2 a b w.2.1) ∧
      roundingHere s t w.1 w.2.2 a b i j w.2.1} ≤ 2557/2^54 := by
  have hp := measurePreserving_prodAssoc (uniform RingTape) (uniform SwitchMasks) (rowDist rows)
  let f := fun w : Sample => Free (record (withRing s w.1) t w.2.2 a b w.2.1) ∧
      roundingHere s t w.1 w.2.2 a b i j w.2.1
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
  refine le_trans ?_ ((add_le_add h₁ (gadget_here s t x a b i j hk)).trans (by norm_num))
  simp only [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro U _
  apply Finset.expect_le_expect
  intro V _
  apply flag_union
  rintro ⟨hh,hs|hg⟩
  · exact Or.inl ⟨hh,hs⟩
  exact Or.inr ⟨hh,hg⟩

def paid (w : Sample) :=
  misses s t w.1 w.2.2 a B i j w.2.1 ∧ tested s t w.1 w.2.2 a b i j w.2.1 reuse

theorem local_bound (hk : FitsKey joint s) (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (paid s t a b i j reuse)) ≤ 4921/2^54 := by
  have ht : (law rows).real {w | tails s t w.1 w.2.2 a b i j reuse w.2.1} ≤ 1182/2^53 := by
    apply Gates.average _ _ (by norm_num)
    exact fun U => tails_bound s t U a b i j rows reuse
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (rounding_free s t a B i j rows hk) ht).trans (by norm_num)))
  exact fun w h => classify s t w.1 w.2.2 a b i j w.2.1 reuse hk ha h.1 h.2
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
