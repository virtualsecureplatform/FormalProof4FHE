import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileErrors

/-! # Body certificates on successfully decoded fresh keys -/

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


/-- The coordinates may be chosen separately at each input, without a circuit bound. -/
def certifies (d : ℕ) (X : Batch k) (T : Finset (Fin M)) : Prop :=
  ∀ Y : Batch k, Y.1 = X.1 → (∀ j ∈ T, Y.2 j = X.2 j) →
    distance k (f (save Y)) (f (save X)) ≤ d

open GSWQuadraticPreimageGSW

def pairAt : Fin M → Finset (Fin N) :=
  Fin.addCases (m := PP) (n := columns g N) (fun _ ↦ ∅) fun c ↦
    match (fullLayout g N).coordinate c with
    | none => ∅
    | some j => if j = encryptedIndex g c then ∅ else {j,encryptedIndex g c}

def pairs (T : Finset (Fin M)) := (T.image (pairAt k)).erase ∅

theorem touched_pair (i : Fin (prime k ^ 2)) (u : Fin M)
    (hi : Avoid.touches (grid k i) g PP u = true) :
    (pairAt k u).card = 2 ∧ pairAt k u ⊆ Lines.line (fits_grid k) i := by
  revert hi
  refine Fin.addCases (m := PP) (n := columns g N) (fun _ ↦ ?_) (fun c ↦ ?_) u
  · simp [Avoid.touches]
  simp only [Avoid.touches,pairAt,Fin.addCases_right]
  cases hc : (fullLayout g N).coordinate c with
  | none => simp
  | some v =>
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨hne,ha⟩,hb⟩
    simp [hne,Finset.insert_subset_iff,Finset.singleton_subset_iff,in_line k i _ ha,in_line k i _ hb]

def easy (d : ℕ) (X : Batch k) : Prop :=
  ∃ T : Finset (Fin M), (pairs k T).card ≤ scale k ^ 6 ∧ certifies k f d X T

theorem missed (T : Finset (Fin M)) (ht : (pairs k T).card ≤ scale k ^ 6) :
    ∃ i, ∀ j ∈ T, Avoid.touches (grid k i) g PP j = false := by
  by_contra! h
  choose u hu he using h
  have hs (i) := touched_pair k i (u i) (Bool.eq_true_of_not_eq_false (he i))
  have hm (i) : pairAt k (u i) ∈ pairs k T := by
    have hn : pairAt k (u i) ≠ ∅ := by
      intro hz
      have hc := (hs i).1
      simp [hz] at hc
    exact Finset.mem_erase.mpr ⟨hn,Finset.mem_image.mpr ⟨u i,hu i,rfl⟩⟩
  let a := fun i ↦ (⟨pairAt k (u i),hm i⟩ : pairs k T)
  have hi : Function.Injective a := by
    intro i j hij
    have hv : pairAt k (u i) = pairAt k (u j) := congrArg Subtype.val hij
    have hp : depth k ≤ prime k :=
      (Nat.pow_le_pow_right (by unfold scale; omega : 0 < scale k)
        (by decide : 2 ≤ 3)).trans (spec k).2.1.le
    obtain ⟨x,y,hxy,hp'⟩ := Finset.card_eq_two.mp (hs i).1
    have h₁ := (hs i).2
    have h₂ := (hs j).2
    rw [hp'] at h₁
    rw [← hv,hp'] at h₂
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff] at h₁ h₂
    exact Lines.unique hp (fits_grid k) hxy h₁.1 h₁.2 h₂.1 h₂.2
  have hc := Fintype.card_le_of_injective a hi
  rw [Fintype.card_coe,Fintype.card_fin] at hc
  exact (prime_bounds k).1.not_ge (hc.trans ht)

theorem easy_near (d : ℕ) (s : Secret k) (X : Batch k)
    (hf : f (save X) = s) (h : easy k f d X) : near k f d s X := by
  obtain ⟨T,ht,hc⟩ := h
  obtain ⟨i,hi⟩ := missed k T ht
  refine ⟨i,?_⟩
  have hm : (removed k (grid k i) s).1 = 0 := by rw [removed_eq]
  have ha := hc (X - removed k (grid k i) s) (by simp [hm]) (by
    intro j hj
    simp only [Prod.snd_sub,Pi.sub_apply,untouched k _ s j (hi j hj),sub_zero])
  rw [hf] at ha
  rw [altered,readView_storeTranscript]
  exact ha

noncomputable def certified (d : ℕ) :=
  mass k (fun s X ↦ f (save X) = s ∧ easy k f d X)

noncomputable def hard (d : ℕ) :=
  mass k (fun s X ↦ f (save X) = s ∧ ¬easy k f d X)

theorem certified_bound (d : ℕ) : certified k f d ≤ mass k (near k f d) := by
  apply Finset.expect_le_expect
  intro s _
  apply Span.mono_E
  intro X
  split
  next h => rw [ite_eq_left (easy_near k f d s X h.1 h.2)]
  split <;> norm_num

theorem split_wins (d : ℕ) : wins k f = certified k f d + hard k f d := by
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    certified,hard,mass,mass,← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro s _
  rw [score,chance,← RandomCheck.indicator,expectation_map,← expectation_add]
  apply congrArg (expectation _)
  funext X
  by_cases h : easy k f d X <;> simp [h,eq_comm]

theorem certified_secure (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j)) (d : ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (certified j (F j) d)) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (certified_bound j (F j) d))
    (near_secure hl B F hf d)

theorem circular_iff_hard (hl : Hard depth) (d : ℕ) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (hard j (F j) d)) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hw B F hf
    refine negligible_of_le ?_ (hw B F hf)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [split_wins j _ d]
    apply le_add_of_nonneg_left
    apply Finset.expect_nonneg
    intro s _
    apply Disclosure.Selective.nonneg_mean
    intro X
    split <;> norm_num
  intro hh B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add (certified_secure hl B F hf d) (hh B F hf))
  intro j
  rw [split_wins j _ d]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
