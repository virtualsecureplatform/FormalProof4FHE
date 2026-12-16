module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldLink

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldCache
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGkrExecution (muTag)
open WhirParameters (goldExt4Size)
noncomputable section
variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) (pr ctx : Digest)

def Safe (w : World) :=
  WhirUniqueScalar.Unique step start q pr muTag w ∧ WhirForkCache.Bound pr ctx step start q w

theorem bound (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ (q : ENNReal) * (1 / 2^200) ∧
      ∀ w ∉ e, Safe step start q pr ctx w := by
  obtain ⟨m,sm,hm⟩ := WhirUniqueScalar.bound step start q pr muTag
  obtain ⟨c,sc,hc⟩ := WhirForkCache.sound pr ctx step start q
  refine ⟨m ∪ c,(measure_union_le _ _).trans ?_,fun w out =>
    ⟨hm w (fun h => out (.inl h)),hc w (fun h => out (.inr h))⟩⟩
  refine (add_le_add sm (sc.trans (WhirForkCache.numeric q (hq.trans (by decide))))).trans ?_
  unfold WhirUniqueScalar.risk
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have cap : (q : ENNReal) ≤ 2^46 := by exact_mod_cast hq
  refine (add_le_add (mul_le_mul_left cap _) le_rfl).trans ?_
  have nz : (goldExt4Size : ENNReal) ≠ 0 := by exact_mod_cast (by decide +kernel : goldExt4Size ≠ 0)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  norm_num [goldExt4Size,WhirParameters.goldilocksPrime]

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldCache
