module
public import FormalProof4FHE.TFHE.PBSDormantBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (reuse i j k l : Bool)
variable (rows : RowLaws stock)

/-- Probability that both operands meet the input contract and renewal fails. -/
theorem parent40 :
    (law rows).real (Set.ofPred (parentFail t reuse i j k l)) ≤ 1/2^40 := by
  have hd : (law rows).real (Set.ofPred (dormancy t reuse i j k l)) ≤ 1/2^68 := by
    refine (measureReal_mono ?_).trans (Dormant.inactive_bound t reuse i j k l rows)
    exact fun _ h => h.1
  have hz : (1:ℝ)/2^630 ≤ 1/2^68 := by gcongr <;> norm_num
  exact (parent_residual t reuse i j k l rows).trans
    ((add_le_add (add_le_add_right hz _) hd).trans (by norm_num))

/-- Unconditional union bound including failures inherited from either child. -/
theorem circuit39 :
    (law rows).real (Set.ofPred (anyFail t reuse i j k l)) ≤
      1/2^39 := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (children40 rows t i j k l) (parent40 t reuse i j k l rows)).trans
    (by norm_num)))
  intro u hu
  apply or_iff_not_imp_left.mpr
  intro h
  have hl : ¬ childFail t false i j u := fun he => h (Or.inl he)
  have hr : ¬ childFail t true k l u := fun he => h (Or.inr he)
  have hy := child_good t i j u false hl
  have hz := child_good t k l u true hr
  have ho := (hu.resolve_left hl).resolve_left (fun he => hr he.2)
  change parentFail t reuse i j k l u
  unfold parentFail
  rw [wires_eq]
  cases reuse
  · exact ⟨hy,hz,ho⟩
  · exact ⟨hy,hy,ho⟩

/-- Final decoded bit and radius, including inherited failures. -/
theorem output39 :
    (law rows).real {w | ¬ (inside (setup w.1.1) (result3 t reuse i j k l w)
      (target reuse i j k l) ∧ decodeWord (readPhase (setup w.1.1)
      (result3 t reuse i j k l w)) = target reuse i j k l)} ≤ 1/2^39 := by
  refine (measureReal_mono ?_).trans (circuit39 t reuse i j k l rows)
  intro w hw
  refine Or.inr (Or.inr ?_)
  intro h
  refine hw ⟨h,?_⟩
  have hc (s : Setup stock) (c : Cipher) :
      (readPhase s c).val ≡ Native.phase s c [ZMOD 2^32] := by
    change ((BitVec.ofInt 32 _).toNat:ℤ) ≡ _ [ZMOD 2^32]
    rw [Native.unsigned,Int.ModEq,Int.emod_emod]
  apply Within.sign (d := 42) _ (by decide)
  exact (Native.close_congr (hc _ _)).mpr h

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
