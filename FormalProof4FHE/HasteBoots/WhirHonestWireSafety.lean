module
public import FormalProof4FHE.HasteBoots.WhirHonestWireKeys

@[expose] public section
/-! Charge collisions and hits of the missing-child sentinel on the joint machine. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireSafety
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirMerkleCache (cache bound)
open WhirMultiProof (Collision)
open WhirSharedMachine (seen history zero_log)
open WhirAdaptiveAudit (penalty)
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

def Safe (w : World) :=
  ¬ Collision (cache step start q w) ∧ ∀ x, cache step start q w x ≠ some 0

theorem protect (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ penalty q ∧ ∀ w ∉ e, Safe step start q w := by
  have a := bound step start q (fun _ _ => ∅) q 0 le_rfl
    (by intro w; simp [WhirMerkleCache.chosen])
  have b := bound step start 0 (fun _ _ => {0}) q 1 (Nat.zero_le _)
    (by intro w; simp [WhirMerkleCache.chosen])
  refine ⟨_,(measure_union_le _ _).trans ((add_le_add a b).trans ?_),?_⟩
  · have cap : (q : ENNReal) ≤ 2^46 := by exact_mod_cast hq
    have first : (q : ENNReal) / 2^512 ≤ 1 / 2^254 := by
      refine (ENNReal.div_le_div_right cap _).trans ?_
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      rw [show (512 : ℕ) = 256 + 256 from rfl, pow_add]
      norm_num
    have second : (1 : ENNReal) / 2^512 ≤ 1 / 2^254 :=
      ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 254 ≤ 512)) _
    simp only [max_eq_left (Nat.zero_le q),max_eq_right (Nat.zero_le 1),Nat.cast_one]
    unfold penalty
    refine le_trans ?_ le_add_self
    refine le_trans ?_ le_self_add
    exact add_le_add (mul_le_mul_of_nonneg_left first bot_le) (mul_le_mul_of_nonneg_left second bot_le)
  intro w out
  refine ⟨fun h => out (.inl (.inl h)),fun x h => out (.inr (.inr ⟨x,0,?_,h,?_⟩))⟩
  · simp [WhirMerkleCache.chosen]
  · simp [cache,seen,history,zero_log]

end
end FormalProof4FHE.HasteBoots.WhirHonestWireSafety
