import FormalProof4FHE.LWE.GSWOneCircularStoredParityPublicBit

/-! # One decisional LWE sample with the remaining native stored key as auxiliary input -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.PublicLWE
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval translated random budget)

variable (k : ℕ) (D : ViewObserver k)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)

def replace (v : View k) (y : R) : View k :=
  let x := unpack (native k) (publicSamples k) v
  storeTranscript (native k) (x.1,Function.update x.2 (Swap.first k) y)

def blind (v : View k) := ($ᵗ R) >>= fun y ↦ D (replace k v y)

def add (a : R) (v : View k) : View k :=
  storeTranscript (native k) (unpack (native k) (publicSamples k) v +
    (0,Pi.single (Swap.first k) a))

def mask (v : View k) := ($ᵗ R) >>= fun a ↦ D (add k a v)

theorem fixed (a : R) (v : View k) :
    add k a v = replace k v ((unpack (native k) (publicSamples k) v).2 (Swap.first k) + a) := by
  unfold add replace
  apply congrArg (storeTranscript (native k))
  apply Prod.ext
  · simp
  funext j
  by_cases h : j = Swap.first k
  · subst j; simp
  simp [h]

theorem same (v : View k) : evalDist (mask k D v) = evalDist (blind k D v) := by
  unfold mask blind
  simp_rw [fixed]
  exact evalDist_bind_bijective_uniform_cross _ (AddGroup.addLeft_bijective
    ((unpack (native k) (publicSamples k) v).2 (Swap.first k))) (fun y ↦ D (replace k v y))

theorem random_eq : evalDist (K >>= mask k D) = evalDist (K >>= blind k D) :=
  evalDist_bind_congr' _ (same k D)

noncomputable def gap :=
  (K >>= D).boolDistAdvantage (K >>= blind k D)

def Secure : Prop :=
  ∀ (B : Polynomial ℕ) (O : ∀ j, ViewObserver j), Small O B →
    negligible (fun j ↦ ENNReal.ofReal (gap j (O j)))

theorem uniform :
    evalDist (U >>= mask k D) = evalDist (U >>= D) := by
  unfold mask
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero ($ᵗ R) (by simp)]
  refine evalDist_bind_congr' _ fun a ↦ ?_
  simp only [ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,
    add,unpack,readView_storeTranscript]
  exact evalDist_bind_bijective_uniform_cross _ (AddGroup.addRight_bijective
    ((0,Pi.single (Swap.first k) a) : Batch k)) (fun x ↦ D (storeTranscript (native k) x))

theorem of_pseudorandom (hp : Pseudorandom) : Secure := by
  intro B O ho
  let T := fun j ↦ mask j (O j)
  have ht : Small T (queryPoly B) := by
    intro j
    rw [query_eval]
    apply random _ (fun a v ↦ O j (add j a v))
    intro a
    exact budget (translated (native j) (publicSamples j)
      (show modulus j = 2^width j by unfold modulus; rfl) (ho j)
      (0,Pi.single (Swap.first j) a)) (Nat.le_succ _)
  refine negligible_of_le ?_ (negligible_ofReal_add (hp _ _ ho) (hp _ _ ht))
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold gap uniformGap ProbComp.boolDistAdvantage T
  rw [← probOutput_congr (rfl : true = true) (random_eq j (O j)),
    probOutput_congr rfl (uniform j (O j)),
    abs_sub_comm (Pr[= true | real (native j) (dimension j) (publicSamples j)
      (fresh j) >>= mask j (O j)].toReal)]
  exact abs_sub_le _ _ _

theorem unchanged :
    evalDist (K >>= blind k (PublicBit.changed k D)) = evalDist (K >>= blind k D) := by
  refine evalDist_bind_congr' _ fun v ↦ ?_
  let a : R := ↑(modulus k / 2 : ℕ)
  have he (y : R) : PublicBit.change k (replace k v y) = replace k v (y+a) := by
    change add k a (replace k v y) = _
    rw [fixed]
    simp only [replace,unpack,readView_storeTranscript,Function.update_self,Function.update_idem]
  unfold blind PublicBit.changed
  simp only [Function.comp_def,he]
  exact evalDist_bind_bijective_uniform_cross _ (AddGroup.addRight_bijective a)
    (fun y ↦ D (replace k v y))

theorem to_bit (h : Secure) : PublicBit.Secure := by
  intro B O ho
  let T := fun j ↦ PublicBit.changed j (O j)
  have ht : Small T (queryPoly B) := by
    intro j
    rw [query_eval]
    exact budget (translated (native j) (publicSamples j)
      (show modulus j = 2^width j by unfold modulus; rfl) (ho j)
      (0,PublicBit.bit j)) (Nat.le_succ _)
  refine negligible_of_le ?_ (negligible_ofReal_add (h _ _ ho) (h _ _ ht))
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold PublicBit.gap gap ProbComp.boolDistAdvantage T
  rw [probOutput_congr rfl (unchanged j (O j)),
    abs_sub_comm (Pr[= true | real (native j) (dimension j) (publicSamples j)
      (fresh j) >>= PublicBit.changed j (O j)].toReal)]
  exact abs_sub_le _ _ _

theorem pseudorandom_iff : Pseudorandom ↔ Secure :=
  ⟨of_pseudorandom,fun h ↦ PublicBit.pseudorandom_iff.mpr (to_bit h)⟩

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure :=
  (PublicBit.circular_iff hl).trans (PublicBit.pseudorandom_iff.symm.trans pseudorandom_iff)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.PublicLWE
