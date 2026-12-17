import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileList

/-! # Correcting a bounded number of output errors after erasure -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


open Tangent.Clique.Direct.Flip.Original (size size_eq)

def distance (s t : Secret k) := (Finset.univ.filter (fun i ↦ s i ≠ t i)).card

noncomputable def codes (d : ℕ) :
    Fin (((Tangent.Clique.Direct.Flip.Original.size+1)^d).eval k) ≃ (Fin d → Option (Fin N)) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,size_eq])

variable {d : ℕ}

noncomputable def repair (a : Fin d → Option (Fin N)) : Guess k :=
  fun v i ↦ MultiKeyAffine.maskedBit (f v i) (decide (some i ∈ Set.range a))

theorem repair_size (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) (a : Fin d → Option (Fin N)) :
    Fits k (repair k f a) ((B+1).eval k) := by
  intro i
  rw [Polynomial.eval_add,Polynomial.eval_one]
  exact (combine (hf i) (Builds.constant _ (decide (some i ∈ Set.range a)))
    MultiKeyAffine.maskedBit).budget (by omega)

theorem repair_exists (v : View k) (s : Secret k) (d : ℕ) (h : distance k (f v) s ≤ d) :
    ∃ a : Fin d → Option (Fin N), repair k f a v = s := by
  let T := Finset.univ.filter fun i ↦ f v i ≠ s i
  have hc : Fintype.card T ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact h
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le hc
  let a := Function.extend b (fun i : T ↦ some i.val) (fun _ ↦ none)
  refine ⟨a,?_⟩
  funext i
  have he : some i ∈ Set.range a ↔ f v i ≠ s i := by
    constructor
    · rintro ⟨j,hj⟩
      by_cases hj' : ∃ l, b l = j
      · obtain ⟨l,rfl⟩ := hj'
        rw [show a (b l) = some l.val from b.injective.extend_apply _ _ _] at hj
        rw [← Option.some.inj hj]
        exact (Finset.mem_filter.mp l.property).2
      simp [a,hj'] at hj
    intro hi
    let l : T := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact ⟨b l,b.injective.extend_apply _ _ _⟩
  cases hx : f v i <;> cases hy : s i <;> simp [repair,MultiKeyAffine.maskedBit,he,hx,hy]

def near (d : ℕ) (s : Secret k) (X : Batch k) : Prop :=
  ∃ i, distance k (f (altered k (grid k i) s (save X))) s ≤ d

theorem near_secure (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) (d : ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (mass j (near j (F j) d))) := by
  let G := fun j i ↦ repair j (F j) (codes j d i)
  refine negligible_of_le ?_ (list_secure hl (B+1) ((Tangent.Clique.Direct.Flip.Original.size+1)^d) G
    (fun j i ↦ repair_size j (F j) B (hf j) _))
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Finset.expect_le_expect
  intro s _
  apply Span.mono_E
  intro X
  by_cases h : near j (F j) d s X
  · obtain ⟨i,hi⟩ := h
    obtain ⟨a,ha⟩ := repair_exists j (F j) _ s d hi
    obtain ⟨l,rfl⟩ := (codes j d).surjective a
    rw [ite_eq_left (show recoverSome j (G j) s X from ⟨i,l,ha⟩)]
    split <;> norm_num
  rw [ite_eq_right h]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
