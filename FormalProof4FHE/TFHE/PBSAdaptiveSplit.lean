module
public import FormalProof4FHE.TFHE.PBSAdaptiveBR
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (reuse i j k l : Bool) (v : Sample)

def ksLarge :=
  let y := wires t reuse i j k l v
  ∃ hk : FitsKey joint (setup v.1.1), ∀ x : Tape stock, x none = 0 → raw x = v.2.1 →
    1/8 - (Wide.budget stock:ℝ) ≤
      |(program (setup v.1.1) t v.1.2.1 v.1.2.2.2.2 hk (Native.combine .nand y.1 y.2)).noise.ks.partialSum
        (ksTerms stock) x|

def switch3 :=
  switchBad (withRing (setup v.1.1) v.1.2.1) t v.2.1
    (branch v.1.1 v.2 false i j) (branch v.1.1 v.2 true k l) reuse v.1.2.2

theorem trial_path (x : Tape stock) (hr : raw x = v.2.1) :
    path3 t reuse i j k l v =
      trial (withRing (setup v.1.1) v.1.2.1) t (raw x)
        (Native.combine .nand (wires t reuse i j k l v).1 (wires t reuse i j k l v).2)
        v.1.2.2.2.2 := by rw [hr]; rfl

theorem addr_path (hk : FitsKey joint (setup v.1.1)) (x : Tape stock) (hx : x none = 0)
    (hr : raw x = v.2.1) :
    (path3 t reuse i j k l v).addr =
      (program (setup v.1.1) t v.1.2.1 v.1.2.2.2.2 hk
        (Native.combine .nand (wires t reuse i j k l v).1 (wires t reuse i j k l v).2)).noise.addr x := by
  rw [trial_path t reuse i j k l v x hr]
  unfold trial
  rw [raw_eq x hx]
  rfl

theorem switch_needed (h : unaccounted t reuse i j k l v) (hs : ¬ switch3 t reuse i j k l v)
    (hn : ¬ window3 t reuse i j k l v) : ksLarge t reuse i j k l v := by
  let s := setup v.1.1
  let y := wires t reuse i j k l v
  let m := program s t v.1.2.1 v.1.2.2.2.2 h.2.1 (Native.combine .nand y.1 y.2)
  have hi : Within (Native.phase s (Native.combine .nand y.1 y.2))
      (Gate.nand.center (Gate.nand.truth i j) (bit reuse i j k l)) (2/42) := by
    have he := Native.gate_margin (d := 42) .nand h.1.1 h.1.2.1
    rw [show Gate.nand.weight = 2 by rfl,Nat.cast_ofNat,Nat.cast_ofNat] at he
    exact he
  refine ⟨h.2.1,fun x hx hr => le_of_not_gt fun he => hn ?_⟩
  have ht : |∑ u, (path3 t reuse i j k l v).addr.term u| ≤ 1200/65536 :=
    not_not.mp hs
  unfold window3
  rw [addr_path t reuse i j k l v h.2.1 x hx hr] at ht ⊢
  exact address_near _ _ (m.toLookup admissible) admissible x hi he ht

theorem rotation_needed (h : unaccounted t reuse i j k l v)
    (hg : ¬ issue (path3 t reuse i j k l v) v.1.2.1)
    (hn : window3 t reuse i j k l v) : brLarge t reuse i j k l v := by
  let s := setup v.1.1
  let y := wires t reuse i j k l v
  let m := program s t v.1.2.1 v.1.2.2.2.2 h.2.1 (Native.combine .nand y.1 y.2)
  intro x hx hr
  apply le_of_not_gt
  intro hb
  have hd := lt_of_not_ge fun he => hg (Or.inl he)
  unfold window3 at hn
  rw [addr_path t reuse i j k l v h.2.1 x hx hr] at hn
  rw [trial_path t reuse i j k l v x hr] at hb hd
  rw [← actual_sum _ _ x hx _ _ h.2.1] at hb
  rw [score_eq _ _ _ _ x hx _ h.2.1] at hd
  have hw := output_near _ _ (m.toLookup admissible) admissible x hn hb hd
  apply h.1.2.2
  have hc (c : Cipher) : (readPhase s c).val ≡ Native.phase s c [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  unfold inside
  apply (Native.close_congr (hc _)).mp
  have he : readPhase s (result3 t reuse i j k l v) = (m.toLookup admissible).word x := by
    have ht := output_eq s t v.1.2.1 v.1.2.2.2.2 x hx y.1 y.2 h.2.1
    rw [hr] at ht
    exact ht
  rw [he,Nat.cast_ofNat]
  exact hw
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
