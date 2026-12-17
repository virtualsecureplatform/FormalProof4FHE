module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGroupRisk

@[expose] public section
/-! Prove the grouped registry check for the native BR sources. The
three groups have different leaf lengths even when all symbols vanish. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeGroupLayout
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestNativeRegistry (main tree witnessRows evaluationKey flags symbols)
open WhirHonestNativeGroups (roots valid)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeTreeSeparation (draw Safe log)
open WhirHonestNativeGroupRisk (program safe distinct)
open WhirHonestAdaptivePlan (value)
open WhirPbsRows (Ciphertext)
open WhirJointSource (Values)
open WhirLiftCache (column)
open WhirMultiProof (raw array array_len raw_len)
noncomputable section

def leaf {n : ℕ} (lc : Digest) (xs : Values n) (b : ℕ) := column lc b (symbols xs b)

theorem length {n : ℕ} (lc : Digest) (xs : Values n) :
    (leaf lc xs 0).length = (utf8 "LWH1").length + 64 + 8 + 8 + n * 16 := by
  unfold leaf column
  rw [List.length_append,array_len _ (array_len raw raw_len)]
  simp only [List.length_append,List.length_ofFn,TranscriptFrame.littleEndian_length]
  rfl

private theorem computed (f : ℕ → Input) (w : World) (d : ℕ) :
    value (WhirHonestRootProgram.program (fun _ x => x) f d) w =
      WhirHonestTree.root w (fun _ x => x) f d :=
  (WhirHonestRootProgram.computed w (fun _ x => x) f d).1

private theorem encoded {n : ℕ} (lc : Digest) (xs : Values n) (w : World) (d : ℕ) :
    value (WhirHonestRootProgram.program (fun _ x => x) (leaf lc xs) d) w =
      WhirHonestTree.root w (column lc) (symbols xs) d :=
  computed (leaf lc xs) w d

theorem valueOf {n : ℕ} (lc : Digest) (xs : Values n) (w : World) :
    value (draw (leaf lc xs)) w = tree w lc xs :=
  encoded lc xs w 19

variable (t : Trusted) (x y : Ciphertext 728) (lc : Digest)

def leaves : Fin 3 → ℕ → Input :=
  ![leaf lc (witnessRows t x y),leaf lc (evaluationKey t),leaf lc (flags t x y)]
def rows : Fin 3 → ℕ := ![84,96,6]
local notation "F" => leaves t x y lc

theorem separate : Function.Injective (fun i => F i 0) := by
  have size (i : Fin 3) : (F i 0).length = (utf8 "LWH1").length + 64 + 8 + 8 + rows i * 16 := by
    fin_cases i
    · exact length lc (witnessRows t x y)
    · exact length lc (evaluationKey t)
    · exact length lc (flags t x y)
  have inj : ∀ i j : Fin 3, rows i = rows j → i = j := by decide
  intro i j h
  have eq := congrArg List.length h
  change (F i 0).length = (F j 0).length at eq
  rw [size,size] at eq
  exact inj i j (by omega)

theorem grouped (w : World) (h : Safe w (log w (program F))) :
    WhirTableSlots.Valid (main t x y w lc) (2^39) := by
  have eq : roots t x y w lc = fun i => value (draw (F i)) w := by
    funext i
    fin_cases i
    · exact (valueOf lc (witnessRows t x y) w).symm
    · exact (valueOf lc (evaluationKey t) w).symm
    · exact (valueOf lc (flags t x y) w).symm
  apply valid
  rw [eq]
  exact distinct F w (separate t x y lc) h

theorem bound :
    law {w | ¬ WhirTableSlots.Valid (main t x y w lc) (2^39)} ≤ WhirSeedOrder.risk (2^22) := by
  refine (measure_mono ?_).trans (safe F)
  exact fun w bad h => bad (grouped t x y lc w h)


theorem numeric :
    law {w | ¬ WhirTableSlots.Valid (main t x y w lc) (2^39)} ≤ 1 / 2^468 := by
  refine (bound t x y lc).trans (le_of_eq ?_)
  rw [WhirSeedOrder.risk,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,
    ENNReal.div_eq_div_iff (by positivity) (by finiteness) (by positivity) (by finiteness),
    ← pow_add,← pow_add,mul_one]
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeGroupLayout
