import FormalProof4FHE.LWE.GSWOneCircularStoredParityPublicLWE

/-! # Splitting the stored view into quadratic and ordinary columns -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Splice
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval translated)
open IntervalCover.Circuit (randomized)

variable (k : ℕ) (D : ViewObserver k)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

def select (h : Fin M → Bool) (x y : Batch k) : Batch k :=
  (Matrix.of (fun i j ↦ if h j then x.1 i j else y.1 i j),
    fun j ↦ if h j then x.2 j else y.2 j)

noncomputable def join (x y : View k) : View k :=
  save (select k (active k) (read x) (read y))

noncomputable def take (P : ProbComp (View k)) (x : View k) :=
  P >>= fun y ↦ D (join k x y)

noncomputable def give (P : ProbComp (View k)) (y : View k) :=
  P >>= fun x ↦ D (join k x y)

theorem wire (h : Fin M → Bool) (y : View k) :
    Builds (wires k) (pull (fun x ↦ save (select k h (read x) (read y))) (wires k)) 0 := by
  let T := fun x ↦ save (select k h (read x) (read y))
  let z := fun x ↦ select k h (read x) (read y)
  have he : pull T (wires k) = pull z (batch (modulus k) N M W) := by
    unfold Circuit.wires stored pull T z
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  rw [he]
  unfold pull batch
  rw [← Set.range_comp]
  have hc (a : Index N M W) : Builds (wires k) {bit a ∘ z} 0 := by
    rcases a with ⟨_|i,j,u⟩
    · cases hj : h j
      · simp only [Function.comp_def,z,select,bit,hj,Bool.false_eq_true,ite_false]
        exact .constant _ _
      · apply Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
        refine ⟨_,⟨(none,j,u),rfl⟩,?_⟩
        simp only [Function.comp_def,z,select,bit,hj,ite_true,unpack]
    · cases hj : h j
      · simp only [Function.comp_def,z,select,bit,of_apply,hj,Bool.false_eq_true,ite_false]
        exact .constant _ _
      · apply Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
        refine ⟨_,⟨(some i,j,u),rfl⟩,?_⟩
        simp only [Function.comp_def,z,select,bit,of_apply,hj,ite_true,unpack]
  simpa only [mul_zero] using! bank _ hc

theorem flip (x y : Batch k) :
    select k (active k) x y = select k (fun j ↦ !(active k j)) y x := by
  apply Prod.ext
  · ext i j
    cases hj : active k j <;> simp [select,hj]
  funext j
  cases hj : active k j <;> simp [select,hj]

theorem take_size (P : ProbComp (View k)) {a : ℕ} (h : Mixture (wires k) D a) :
    Mixture (wires k) (take k D P) a := by
  simpa only [zero_add] using! randomized P (fun y x ↦ join k x y) D (wire k (active k)) h

theorem give_size (P : ProbComp (View k)) {a : ℕ} (h : Mixture (wires k) D a) :
    Mixture (wires k) (give k D P) a := by
  have hw (x : View k) : Builds (wires k) (pull (join k x) (wires k)) 0 := by
    unfold join
    simp_rw [flip]
    exact wire k _ _
  simpa only [zero_add] using! randomized P (join k) D hw h

theorem take_give (P Q : ProbComp (View k)) :
    evalDist (P >>= take k D Q) = evalDist (Q >>= give k D P) := by
  unfold take give
  rw [evalDist_bind_bind_swap]

noncomputable def shuffle (x : Batch k × Batch k) : Batch k × Batch k :=
  (select k (active k) x.1 x.2,select k (active k) x.2 x.1)

theorem inv : Function.Involutive (shuffle k) := by
  intro x
  apply Prod.ext <;> apply Prod.ext
  · ext i j; cases h : active k j <;> simp [shuffle,select,h]
  · funext j; cases h : active k j <;> simp [shuffle,select,h]
  · ext i j; cases h : active k j <;> simp [shuffle,select,h]
  · funext j; cases h : active k j <;> simp [shuffle,select,h]

theorem ideal_law :
    evalDist (U >>= take k D U) = evalDist (U >>= D) := by
  simp only [ideal,take,join,unpack,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    pure_bind,readView_storeTranscript]
  let G := fun x : Batch k × Batch k ↦ D (save x.1)
  have he := evalDist_bind_bijective_uniform_cross (shuffle k) (inv k).bijective G
  rw [evalDist_bind,← FiniteProduct.evalDist_independent_uniform_product,← evalDist_bind] at he
  conv_rhs at he => rw [evalDist_bind,← FiniteProduct.evalDist_independent_uniform_product,
    ← evalDist_bind]
  simp only [bind_assoc,pure_bind,G,shuffle] at he
  refine he.trans ?_
  refine evalDist_bind_congr' _ fun x ↦ ?_
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem active_first : active k (Swap.first k) = false :=
  public_untouched k _

theorem change (x : View k) (y : Batch k) :
    PublicBit.change k (join k x (save y)) =
      join k x (save (y + (0,PublicBit.bit k))) := by
  simp only [PublicBit.change,join,unpack,readView_storeTranscript]
  apply congrArg (storeTranscript (native k))
  apply Prod.ext
  · simp [select]
  funext j
  by_cases hj : j = Swap.first k
  · subst j; simp [select,active_first]
  simp [select,PublicBit.bit,hj]

theorem blind_law :
    evalDist (K >>= take k (PublicBit.changed k D) U) = evalDist (K >>= take k D U) := by
  refine evalDist_bind_congr' _ fun x ↦ ?_
  simp only [take,ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,
    PublicBit.changed,change]
  exact evalDist_bind_bijective_uniform_cross _
    (AddGroup.addRight_bijective ((0,PublicBit.bit k) : Batch k))
    (fun y ↦ D (join k x (save y)))

noncomputable def gap :=
  (K >>= D).boolDistAdvantage (K >>= take k D U)

def Secure : Prop :=
  ∀ (B : Polynomial ℕ) (O : ∀ j, ViewObserver j), Small O B →
    negligible (fun j ↦ ENNReal.ofReal (gap j (O j)))

theorem of_pseudorandom (hp : Pseudorandom) : Secure := by
  intro B O ho
  let T := fun j ↦ take j (O j) (ideal (native j) (dimension j) (publicSamples j))
  have ht : Small T B := fun j ↦ take_size j _ _ (ho j)
  refine negligible_of_le ?_ (negligible_ofReal_add (hp _ _ ho) (hp _ _ ht))
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold gap uniformGap ProbComp.boolDistAdvantage T
  rw [probOutput_congr rfl (ideal_law j (O j)),
    abs_sub_comm (Pr[= true | real (native j) (dimension j) (publicSamples j)
      (fresh j) >>= T j].toReal)]
  exact abs_sub_le _ _ _

theorem to_bit (h : Secure) : PublicBit.Secure := by
  intro B O ho
  let T := fun j ↦ PublicBit.changed j (O j)
  have ht : Small T (queryPoly B) := by
    intro j
    rw [query_eval]
    exact IntervalCover.Circuit.Gates.Decode.budget (translated (native j) (publicSamples j)
      (show modulus j = 2^width j by unfold modulus; rfl) (ho j)
      (0,PublicBit.bit j)) (Nat.le_succ _)
  refine negligible_of_le ?_ (negligible_ofReal_add (h _ _ ho) (h _ _ ht))
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold PublicBit.gap gap ProbComp.boolDistAdvantage T
  rw [probOutput_congr rfl (blind_law j (O j)),
    abs_sub_comm (Pr[= true | real (native j) (dimension j) (publicSamples j)
      (fresh j) >>= PublicBit.changed j (O j)].toReal)]
  exact abs_sub_le _ _ _

theorem pseudorandom_iff : Pseudorandom ↔ Secure :=
  ⟨of_pseudorandom,fun h ↦ PublicBit.pseudorandom_iff.mpr (to_bit h)⟩

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure :=
  (PublicBit.circular_iff hl).trans (PublicBit.pseudorandom_iff.symm.trans pseudorandom_iff)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Splice
