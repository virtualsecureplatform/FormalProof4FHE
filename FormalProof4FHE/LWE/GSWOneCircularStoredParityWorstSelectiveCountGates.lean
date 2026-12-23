import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRows

/-! # Circuit cost and worst row of the binary compression hybrid -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic


local notation "U" => Fin D → Bool
local notation "V" => Fin M → R
local notation "bs" => Fin N → Fin D → Bool
local notation "err" => ProbComp.sampleIID M (narrow k)
variable (F : Secret k → Guess k)

def rowCoins (i j : Fin N) : ProbComp ((Fin D → R) × (Fin M → R)) :=
  if j = i then pure (0,0)
  else if j.val < i.val then do
    let y ← $ᵗ V
    return (0,y)
  else do
    let u ← $ᵗ U
    let e ← err
    return (binaryEmbed u,e)

theorem replacement (i : Fin N) (x : ShortBatch k) :
    insert k i x.1 x.2 = (fun r ↦ rows i 0 r x) <$> Fin.mOfFn N (rowCoins k i) := by
  have he (j : Fin N) :
      (if j = i then pure x.2 else sampler k i.val x.1 j) =
        row i j 0 x <$> rowCoins k i j := by
    unfold rowCoins Affine.Lossy.Gates.row sampler
    split <;> simp [*,monad_norm]
    split <;> simp [*,realRow,monad_norm]
  unfold insert sampleRowMatrix
  simp_rw [he]
  rw [← FormalProof4FHE.FiniteProduct.map_fin_mOfFn,Functor.map_map]
  rfl

def coinsFor (i : Fin N) : ProbComp (Randomness k) := do
  let r ← Fin.mOfFn N (rowCoins k i)
  let B ← $ᵗ AType
  let s ← $ᵗ Secret k
  let e ← ProbComp.sampleIID M (fresh k)
  return (0,i,r,B,s,e)

theorem cost_bound (i : Fin N) {a : ℕ} (hf : ∀ s, Fits k (F s) a) :
    Mixture (batch (modulus k) D M (width k)) (test k I F i) (gates N D M (width k) a) := by
  have he : test k I F i =
      fun x ↦ coinsFor k i >>= fun t ↦ pure (indexedEvaluate k I F t x) := by
    funext x
    simp only [test,replacement,map_eq_bind_pure_comp,Function.comp_def,indexedDriver,
      Correction.Affine.Lossy.check,coinsFor,indexedEvaluate,outcome,bind_assoc,pure_bind]
  rw [he]
  apply of_coins
  rintro ⟨b,l₀,r,B,s,e⟩
  have hq : modulus k = 2^(width k) := by unfold modulus; rfl
  let A := fun x ↦ mix k I (rows l₀ b r x) B
  have ha : ∀ l j, Has (batch (modulus k) D M (width k)) (width k)
      (fun x ↦ A x l j) (rowCost D (width k)) := by
    intro l j
    cases h : I j
    · simp only [A,mix,Matrix.of_apply,h,Bool.false_eq_true,ite_false]
      exact (constant _).budget (Nat.zero_le _)
    simp only [A,mix,Matrix.of_apply,h,ite_true]
    exact rows_size hq l₀ b r l j
  exact build k (F s) (hf s) s e A (fun x ↦ binaryEmbed s ᵥ* A x)
    ha (linear hq _ ha _) (Nat.le_add_left _ _)



noncomputable def chanceAt (p : ℕ) := Pr[= true | hybrid k I F p].toReal

noncomputable def rowGap (i : Fin N) :=
  LearningWithErrors.realAdvantage (binary D M (narrow k)) (test k I F i)

theorem gap_eq (i : Fin N) : rowGap k I F i =
    |chanceAt k I F i.val - chanceAt k I F (i.val+1)| := by
  rw [rowGap,advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage,
    probOutput_congr rfl (real_step k I F i),probOutput_congr rfl (random_step k I F i)]
  rfl

theorem largest : ∃ i, |chanceAt k I F N - chanceAt k I F 0| ≤ (N:ℝ) * rowGap k I F i := by
  let _ : Nonempty (Fin N) := ⟨⟨0,by have := dimension_ge k; omega⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (rowGap k I F) Finset.univ_nonempty
  have h (t : ℕ) (ht : t ≤ N) :
      |chanceAt k I F t - chanceAt k I F 0| ≤ (t:ℝ)*rowGap k I F i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((t:ℝ) * _)]
      refine (abs_sub_le _ (chanceAt k I F t) _).trans (add_le_add ?_ (ih (by omega)))
      rw [abs_sub_comm]
      exact (gap_eq k I F ⟨t,ht⟩).symm.le.trans (hi _ (Finset.mem_univ _))
  exact ⟨i,h N le_rfl⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
