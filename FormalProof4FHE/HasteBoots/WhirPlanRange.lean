module
public import FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundleExists
public import FormalProof4FHE.HasteBoots.WhirLiftFinal

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPlanRange
open NativeFields (goldilocksModulus)
open ConcreteNTTWordRootConstruction (construct lift)
open ConcreteNTTWordSquareRoot (Outcome)
open ConcreteNTTGoldTable (newTable)

def ok : Outcome → Bool
  | .root _ => true
  | _ => false

theorem earlier (p q s z n : ℕ) (r start : ℕ) (smaller : r ≤ n)
    (done : ok (lift p q s z n start) = true) :
    ok (lift p q s z r start) = true := by
  induction n generalizing r start with
  | zero =>
    have : r = 0 := by omega
    subst r
    exact done
  | succ n ih =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [lift] at done ⊢
      cases h : ConcreteNTTWordSquareRoot.sqrt p q s z start <;> rw [h] at done
      · exact ih r _ (by omega) done
      · contradiction
      · contradiction

theorem root18 : ok (construct goldilocksModulus 18) = true := by decide +kernel

-- The cached cyclic driver admits domain logs through 28 and uses half-size plans.
theorem root27 : ok (construct goldilocksModulus 27) = true := by decide +kernel

theorem root_exists (n : ℕ) (hi : n ≤ 27) :
    ∃ answer, ConcreteNTTInitializedRootConstruction.goldilocks n = .root answer := by
  have hit : ok (construct goldilocksModulus n) = true := by
    have h := root27
    unfold construct at h ⊢
    dsimp only at h ⊢
    split at h
    · contradiction
    · exact earlier _ _ _ _ _ _ _ hi h
  rw [ConcreteNTTInitializedRootConstruction.goldilocks,
    ConcreteNTTInitializedRootConstruction.newRoot_eq _ _ (by decide)]
  change ∃ answer, construct goldilocksModulus n = .root answer
  cases h : construct goldilocksModulus n <;> rw [h] at hit
  · exact ⟨_,rfl⟩
  · contradiction
  · contradiction

theorem tables (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 27) :
    ∃ t, newTable n = .created t := by
  obtain ⟨answer,h⟩ := root_exists n hi
  exact ClassicalGoldRoleBundleExists.newTable_created n answer
    (not_lt.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) lo)) h

/-- The scalar plan requires at least 16 coefficients. The upper bound
comes from the admitted physical geometry of the stage. -/
def Geometry (width logical : ℕ) : Option ℕ → Prop
  | none => True
  | some size => size = 2^size.log2 ∧ 16 ≤ size ∧ width ≤ size ∧ size ≤ 2^logical*width

theorem supported {laneVars width logical : ℕ} {tag : Option ℕ}
    (power : 2^laneVars = width) (fit : 2^logical*width ≤ 2^18)
    (geo : Geometry width logical tag) :
    WhirLiftFinal.Supported laneVars logical tag := by
  cases tag with
  | none => trivial
  | some size =>
    obtain ⟨eq,minSize,lo,hi⟩ := geo
    have lower : 4 ≤ size.log2 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (minSize.trans_eq eq)
    have upper : size.log2 ≤ 18 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (eq.symm.trans_le (hi.trans fit))
    exact ⟨eq,power.trans_le lo,by rw [pow_add,power,Nat.mul_comm]; exact hi,
      tables _ lower (by omega)⟩

end FormalProof4FHE.HasteBoots.WhirPlanRange
