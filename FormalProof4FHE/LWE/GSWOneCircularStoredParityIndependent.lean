import FormalProof4FHE.LWE.GSWOneCircularStoredParitySplice

/-! # A comparison of the joint key with the product of its two marginals -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Independent
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval translated)
open Rigidity.Public (operational display)
open Splice (select join take give take_give give_size)
open scoped Classical

variable (k : ℕ) (D : ViewObserver k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

def offset : Batch k := (-(genuine k).1,0)

def ordinary (x : View k) := D (save (read x + offset k))

theorem uniform : evalDist (U >>= ordinary k D) = evalDist (U >>= D) := by
  simp only [ideal,ordinary,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,
    unpack,readView_storeTranscript]
  exact evalDist_bind_bijective_uniform_cross _ (AddGroup.addRight_bijective (offset k))
    (fun y ↦ D (save y))

theorem affine (x : View k) (s : Secret k) (A : AType) (e : Body k) :
    join k x (save (((A,binaryEmbed s ᵥ* A + e) : Batch k) + offset k)) =
      join k x (display k (s,((A + (offset k).1,
        binaryEmbed s ᵥ* (A + (offset k).1) + e) + actual k (s,(A,0))))) := by
  rw [split_signal]
  simp only [join,display,unpack,readView_storeTranscript,offset,applyShift,
    Prod.mk_add_mk,add_zero,vecMul_add,vecMul_neg]
  apply congrArg (storeTranscript (native k))
  apply Prod.ext
  · rfl
  funext j
  cases hj : active k j
  · simp only [select,hj,Bool.false_eq_true,ite_false,Pi.add_apply,Pi.neg_apply,
      inactive k s j,genuine,Pi.zero_apply]
    abel
  simp only [select,hj,ite_true]

theorem one_side (x : View k) :
    evalDist (Z >>= ordinary k (fun y ↦ D (join k x y))) =
      evalDist (K >>= fun y ↦ D (join k x y)) := by
  conv_rhs => rw [evalDist_bind,operational,← evalDist_bind]
  simp only [zero,binary,embeddedBatchProblem,LearningWithErrors.distr,source,Pair.instanceDraw,
    target,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,ordinary,
    unpack,readView_storeTranscript]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross _
    (AddGroup.addRight_bijective (offset k).1)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun e ↦ ?_
  rw [affine]
  rfl

theorem product_law :
    evalDist (Z >>= ordinary k (give k D K)) = evalDist (K >>= take k D K) := by
  unfold ordinary give take
  rw [evalDist_bind_bind_swap]
  exact evalDist_bind_congr' _ (one_side k D)

theorem random_law :
    evalDist (U >>= ordinary k (give k D K)) = evalDist (K >>= take k D U) :=
  (uniform k _).trans (take_give k D K U).symm

noncomputable def gap := (K >>= D).boolDistAdvantage (K >>= take k D K)

noncomputable def expense :=
  LearningWithErrors.realAdvantage (binary N M (fresh k))
    (liftObserver (native k) N (publicSamples k) (ordinary k (give k D K)))

theorem comparison : |gap k D - Splice.gap k D| ≤ expense k D := by
  unfold gap Splice.gap expense
  rw [← zero_advantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (product_law k D),probOutput_congr rfl (random_law k D)]
  exact (abs_abs_sub_abs_le _ _).trans_eq (by rw [sub_sub_sub_cancel_left,abs_sub_comm])

variable (O : ∀ j, ViewObserver j) {P : Polynomial ℕ}

noncomputable def reduction (j : ℕ) :=
  ordinary j (give j (O j) (real (native j) (dimension j) (publicSamples j) (fresh j)))

theorem small (ho : Small O P) : Small (reduction O) (queryPoly P) := by
  intro j
  rw [query_eval]
  have hg := give_size j (O j) (real (native j) (dimension j) (publicSamples j) (fresh j)) (ho j)
  exact IntervalCover.Circuit.Gates.Decode.budget (translated (native j) (publicSamples j)
    (show modulus j = 2^width j by unfold modulus; rfl) hg (offset j)) (Nat.le_succ _)

theorem negligible_expense (hl : Hard dimension) (ho : Small O P) :
    negligible (fun j ↦ ENNReal.ofReal (expense j (O j))) := by
  exact Restriction.wide_negligible (r := dimension)
    (fun j ↦ liftObserver (native j) (dimension j) (publicSamples j) (reduction O j))
    (zero_native _ hl (small O ho))

def Secure : Prop :=
  ∀ (B : Polynomial ℕ) (A : ∀ j, ViewObserver j), Small A B →
    negligible (fun j ↦ ENNReal.ofReal (gap j (A j)))

theorem of_expense
    (hc : negligible (fun j ↦ ENNReal.ofReal (expense j (O j)))) :
    negligible (fun j ↦ ENNReal.ofReal (gap j (O j))) ↔
      negligible (fun j ↦ ENNReal.ofReal (Splice.gap j (O j))) := by
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith [comparison j (O j),neg_le_abs (gap j (O j) - Splice.gap j (O j))]
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith [comparison j (O j),le_abs_self (gap j (O j) - Splice.gap j (O j))]

theorem equivalent (hl : Hard dimension) (ho : Small O P) :
    negligible (fun j ↦ ENNReal.ofReal (gap j (O j))) ↔
      negligible (fun j ↦ ENNReal.ofReal (Splice.gap j (O j))) :=
  of_expense O (negligible_expense O hl ho)

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure := by
  rw [Splice.circular_iff hl]
  exact ⟨fun h B A ha ↦ (equivalent A hl ha).mpr (h B A ha),
    fun h B A ha ↦ (equivalent A hl ha).mp (h B A ha)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Independent
