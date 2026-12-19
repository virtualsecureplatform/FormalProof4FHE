module
public import FormalProof4FHE.TFHE.PBSAdaptiveJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
variable {p : Params} {u : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω] {m : NoiseModel p u μ}

namespace Triple

theorem address_mid {z : ℤ} (a b : Bool) (l : Lookup m (fun _ => z) positive)
    (hp : valid p = true) (x : Ω)
    (hin : Within z (Gate.nand.center a b) (2/42))
    (hr : |m.ks.partialSum (ksTerms p) x| < 1/8 - (Wide.budget p - 24/4096:ℝ))
    (hs : |∑ i, (m.addr x).term i| ≤ 816/65536)
    : Near a b (m.addr x).index := by
  obtain ⟨e,hm,he⟩ := hin
  have ha : |m.addressError x + (e:ℝ)/2^32| < 1/8 := by
    have h := add_le_add (modSwitch_remainder (m.addr x)) hs
    have ht := abs_add_le (modSwitchError (m.addr x) - ∑ i, (m.addr x).term i) (∑ i, (m.addr x).term i)
    rw [sub_add_cancel] at ht
    simp only [NoiseModel.addressError,add_assoc]
    refine (abs_add_le _ _).trans_lt ?_
    apply add_lt_of_lt_sub_right
    refine hr.trans_le (sub_le_sub_left ?_ _)
    unfold Wide.budget
    push_cast
    rw [show ∀ a b : ℝ, a + (b + 1200/65536) + 98/2048 - 24/4096 =
        a + (b + 816/65536) + 98/2048 by intros; ring,← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (switchError_le _) (ht.trans h))) (he.le.trans (by norm_num)))
  obtain ⟨i,hi⟩ := l.index hp x
  obtain ⟨j,hj⟩ := Int.modEq_iff_add_fac.mp hm
  have hj' := congrArg (fun z : ℤ => (z:ℝ)) hj
  push_cast at hj'
  have hv : SamePhase ((Gate.nand.center a b:ℝ)/2^32 + (m.addressError x + (e:ℝ)/2^32))
      (((m.addr x).index:ℝ)/2048) := by
    refine ⟨i+j,?_⟩
    push_cast
    linarith only [hi,hj']
  obtain ⟨z,hz⟩ := hv
  refine ⟨z,?_⟩
  rw [abs_lt] at ha ⊢
  exact_mod_cast (show -((2:ℝ)^29) < (((m.addr x).index:ℝ) + 2048*z)*2^21 - Gate.nand.center a b ∧
    (((m.addr x).index:ℝ) + 2048*z)*2^21 - Gate.nand.center a b < 2^29 by
    constructor <;> linarith only [ha,hz])

theorem terms_mid (s : Setup stock) (h : |signedSum s.key (lowField s)| < 51) :
    |∑ i, (s.address 0 0).term i| ≤ 816/65536 := by
  have he : signedSum s.key (lowField s) = (∑ i, (s.address 0 0).term i)*4096 := by
    rw [signedSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [cost, z, field_eq, AddressData.term, show stock.lowBits = 16 by rfl,
      show (s.address 0 0).key = s.key by rfl]
    cases s.key i <;> norm_num <;> ring
  rw [he, abs_mul] at h
  norm_num at h
  linarith


theorem low_mid (s : Setup stock) (t : Twiddles) (r : RowWords) (ct : Cipher) (W : SwitchMasks)
    (h : ¬ mid s (mask s (keyErrors r) ct W)) :
    |∑ i, (trial s t r ct W).addr.term i| ≤ 816/65536 := by
  unfold mid at h
  rw [fields_eq] at h
  have he := terms_mid (loaded s ct W) (not_not.mp h)
  simp only [trial,Trial.addr,AddressData.term,AddressData.res,fixed_mask] at he ⊢
  exact he

variable (t : Twiddles) (reuse i j k l : Bool) (v : Sample)
theorem severe_needed (h : unaccounted t reuse i j k l v) (hs : ¬ mid (setup v.1.1) (picked t reuse i j k l v))
    (hn : ¬ window3 t reuse i j k l v) : ksEvent t reuse i j k l margin v := by
  let s := setup v.1.1
  let y := wires t reuse i j k l v
  let m := program s t v.1.2.1 v.1.2.2.2.2 h.2.1 (Native.combine .nand y.1 y.2)
  have hi : Within (Native.phase s (Native.combine .nand y.1 y.2))
      (Gate.nand.center (Gate.nand.truth i j) (bit reuse i j k l)) (2/42) := by
    have he := Native.gate_margin (d := 42) .nand h.1.1 h.1.2.1
    rw [show Gate.nand.weight = 2 by rfl,Nat.cast_ofNat,Nat.cast_ofNat] at he
    exact he
  intro x hx hr
  apply le_of_not_gt
  intro he
  apply hn
  have ht : |∑ u, (path3 t reuse i j k l v).addr.term u| ≤ 816/65536 :=
    low_mid (withRing s v.1.2.1) t v.2.1 (Native.combine .nand y.1 y.2) v.1.2.2.2.2 hs
  unfold window3
  rw [addr_path t reuse i j k l v h.2.1 x hx hr] at ht ⊢
  refine address_mid _ _ (m.toLookup admissible) admissible x hi ?_ ht
  change |ksValue s (Native.combine .nand y.1 y.2) x| < 1/8 - (margin:ℝ) at he
  unfold margin at he
  push_cast at he
  exact he

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
