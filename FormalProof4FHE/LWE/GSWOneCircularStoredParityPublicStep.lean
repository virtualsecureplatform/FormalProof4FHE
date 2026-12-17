import FormalProof4FHE.LWE.GSWOneCircularStoredParitySwap

/-! # A single ordinary public LWE body under the full native key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Swap
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open scoped Classical

variable (k : ℕ) (f : Guess k) (i : Fin (count k)) (l : Label k) (b : Bool)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Y" => Body k

def exchange (v : View k) : View k :=
  let x := unpack (native k) (publicSamples k) v
  storeTranscript (native k) (mat k i x.1,vec k i x.2)

theorem rewire : Builds (wires k) (pull (exchange k i) (wires k)) 0 := by
  apply Builds.wires
  unfold wires stored pull exchange batch
  rw [Set.image_image,← Set.range_comp]
  simp only [Function.comp_def,readView_storeTranscript]
  rintro _ ⟨⟨a,j,t⟩,rfl⟩
  cases a with
  | none => exact ⟨_,⟨(none,perm k i j,t),rfl⟩,rfl⟩
  | some x => exact ⟨_,⟨(some x,perm k i j,t),rfl⟩,rfl⟩

variable {P : Polynomial ℕ}

theorem prepare (w : R) (j : Fin N)
    (hf : Builds (wires k) {fun v ↦ f v j} (P.eval k)) :
    Builds (wires k) {fun v ↦ f (route k i w v) j} ((queryPoly P).eval k) := by
  let z : Batch k := (0,Pi.single i w - Pi.single (first k) w)
  have h := (translate (native k) (publicSamples k) (show modulus k = 2^width k by
    unfold modulus; rfl) (fun v ↦ f v j) hf z).subst (exchange k i)
  have ht := Builds.series (rewire k i) h
  rw [zero_add] at ht
  unfold pull at ht
  rw [Set.image_singleton] at ht
  rw [query_eval]
  apply Builds.budget _ (Nat.le_succ _)
  simpa only [Function.comp_def,exchange,route,z,unpack,readView_storeTranscript,
    Prod.mk_add_mk,add_zero] using ht

noncomputable def budget (B : Polynomial ℕ) :=
  queryPoly B + queryPoly B + 1 + queryPoly B + 1

theorem compile (hf : ∀ j, Builds (wires k) {fun v ↦ f v j} (P.eval k)) (j : Fin N) :
    Builds (wires k) {fun v ↦ candidate k f i l b v j} ((budget P).eval k) := by
  have h := fun j ↦ prepare k f i (level k l b) j (hf j)
  have ht := combine (combine (h l.u) (h l.v) (· && ·)) (h j)
    (fun t x ↦ if t = b then x else false)
  simp only [budget,Polynomial.eval_add,Polynomial.eval_one]
  have he (s : Secret k) : filterGuess k l b s j = if tag k l s = b then s j else false := by
    unfold filterGuess
    split <;> rfl
  simp only [candidate,he,tag]
  exact ht

def Stable : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j) (a : ∀ j, ZMod (modulus j)),
    (∀ j t, Builds (wires j) {fun x ↦ F j x t} (B.eval j)) →
    (∀ j, a j = 0 ∨ ∃ u < j, a j = Step.unitAt j u) →
    negligible (fun j ↦ ENNReal.ofReal (delta j (F j) (a j)))

theorem represent (v : Y) (hv : Step.Allowed k v) :
    ∃ (i : Fin M) (a : R), v = Pi.single i a ∧ (a = 0 ∨ ∃ j < k, a = Step.unitAt k j) := by
  rcases hv with rfl|⟨j,_,t,ht,rfl⟩
  · exact ⟨first k,0,by simp,.inl rfl⟩
  exact ⟨j,_,rfl,.inr ⟨t,ht,rfl⟩⟩

theorem circular_iff (hl : Hard dimension) : Circular ↔ Stable := by
  constructor
  · intro hc B F a hf _
    refine negligible_of_le ?_ ((circular_iff_oneWay hl).mp hc B F hf)
    intro j
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (positive j _ _))
  intro hs
  apply (Step.circular_iff hl).mpr
  intro B F v hf hv
  choose I a hI ha using fun j ↦ represent j (v j) (hv j)
  choose L hL using fun j ↦ label j (I j)
  let G := fun d j ↦ candidate j (F j) (I j) (L j) d
  have hn (d : Bool) := hs (budget B) (G d) a (fun j ↦ compile j _ _ _ _ (hf j)) ha
  have ht := Lossy.Hash.small_chance
  refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add (hn false) (hn true))
    (negligible_ofReal_add ht ht))
  intro j
  rw [hI j]
  exact ENNReal.ofReal_le_ofReal (transfer j _ _ _ (hL j) _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Swap
