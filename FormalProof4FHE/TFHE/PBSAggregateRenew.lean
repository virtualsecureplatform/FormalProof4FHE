module
public import FormalProof4FHE.TFHE.PBSAggregateGadget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy
variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
  (a b : Tree) (i j : Bool) (W : SwitchMasks)
local notation "S" => withRing s R

def close (d : ℕ) (ct : Cipher) (v : Bool) :=
  Within (Native.phase s ct) (encodeWord v) (1/(d:ℝ))

def misses (d : ℕ) :=
  inside s (run S t r W a) i ∧ inside s (run S t r W b) j ∧
    ¬ close s d (run S t r W (.gate a b)) (Gate.nand.truth i j)

variable (c : Certificate)

theorem rotate (hk : FitsKey joint s) (h : misses s t R r a b i j W c.limits.d)
    (hg : ¬ issue c.rounding (current s t r a b R W) R)
    (hn : Near i j (current s t r a b R W).addr.index) :
    rotationBody s t R r a b i j c.reserve W := by
  refine ⟨hn,fun e => hg (Or.inr e),?_⟩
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
  have hw := output_at c.rounding (1/c.limits.d) _ _ (m.toLookup admissible) admissible x hn hb hd
  apply h.2.2
  have hc (c : Cipher) : (readPhase s c).val ≡ Native.phase s c [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  unfold close
  apply (Native.close_congr (hc _)).mp
  have he : readPhase s (run S t r W (.gate a b)) = (m.toLookup admissible).word x := by
    have ht := output_eq s t R W x hx (run S t r W a) (run S t r W b) hk
    rw [hr] at ht
    exact ht
  rw [he]
  push_cast at hw
  exact hw


variable (reuse : Bool)
local notation "B" => second reuse a b

def tails (V : SwitchMasks) :=
  rotation s t R r a B i j c.reserve V ∨
    tailEvent s t R r a b reuse margin V ∨ jointEvent s t R r a b reuse V

theorem tails_bound (rows : RowLaws stock) (hc : c.accepts) :
    (dist rows).real {w | tails s t R w.2 a b i j c reuse w.1} ≤
      511*(1/2^(c.rowBits+1)) + 320/2^54 := by
  refine (measureReal_union_le _ _).trans (add_le_add (br_bound s t R a B i j c.reserve rows
    (bits := c.rowBits) hc) ((measureReal_union_le _ _).trans
    ((add_le_add (ks_bound s t R a b reuse rows margin_ok)
      (moderate s t R a b reuse rows)).trans (by norm_num))))

theorem classify (hk : FitsKey joint s)
    (h : misses s t R r a B i j W c.limits.d) (ht : tested s t R r a b i j W reuse) :
    (Free (record S t r a B W) ∧ roundingHere c s t a B i j R r W) ∨
      tails s t R r a b i j c reuse W := by
  rcases ht with ⟨hf,ht⟩|⟨hu,hn,hm⟩
  · by_cases hr : roundingHere c s t a B i j R r W
    · exact Or.inl ⟨hf,hr⟩
    obtain ⟨hs,hg⟩ := not_or.mp hr
    right
    by_cases hn : inWindow s t R r a B i j W
    · exact Or.inl ⟨hf,rotate s t R r a B i j W c hk h (fun he => hg ⟨hn,he⟩) hn⟩
    have hu := ht.resolve_left hn
    rcases outside_inputs s t R r a B i j W hk ⟨h.1,h.2.1⟩ hs hn with hq | ⟨hm,hq⟩
    · exact Or.inr (Or.inl ⟨hu,hq⟩)
    exact Or.inr (Or.inr ⟨hf,hm,hu,hq⟩)
  have hs : ¬ largeSwitch S t r a B W := by
    have he := low_mid S t r (query S t r a B W) W hm
    exact not_not.mpr (he.trans (by norm_num))
  exact Or.inr (Or.inr (Or.inl ⟨hu,(outside_inputs s t R r a B i j W hk ⟨h.1,h.2.1⟩ hs hn).resolve_right
    (fun he => hm he.1)⟩))

def paid (d : ℕ) (w : Sample) :=
  misses s t w.1 w.2.2 a B i j w.2.1 d ∧ tested s t w.1 w.2.2 a b i j w.2.1 reuse

variable (rows : RowLaws stock)

theorem local_bound (hc : c.accepts) (hl : FitsKey c.limits s) (hk : FitsKey joint s) (ha : ActiveKey s) :
    (law rows).real (Set.ofPred (paid s t a b i j reuse c.limits.d)) ≤ c.probability := by
  have ht : (law rows).real {w | tails s t w.1 w.2.2 a b i j c reuse w.2.1} ≤
      511*(1/2^(c.rowBits+1)) + 320/2^54 := by
    apply Gates.average _ _ (by positivity)
    exact fun U => tails_bound s t U a b i j c reuse rows hc
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (rounding_free c s t a B i j rows hl ha) ht).trans ?_))
  · exact fun w h => classify s t w.1 w.2.2 a b i j w.2.1 c reuse hk h.1 h.2
  unfold Certificate.probability
  linarith
end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
