import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountAnyMatch

/-! # Small phase errors in the planted signed SIS game -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (i : Fin (Fragile.prime k ^ 2)) (s : Secret k)



open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

open Correction.Affine.Digits
open Fragile (transport eraseMap leg signedPrefix possible plantedMass)
local notation "read" => unpack (native k) (publicSamples k)
local notation "j₀" => Swap.first k


variable {L : Type} (p : View k → L) (m : ℕ)

variable {Y : LinesAt k → Type} [∀ a, Fintype (Y a)] [∀ a, Nonempty (Y a)]
    (b : ∀ a, Y a → Body k)

def approxHolds (t : L) (w : Body k) : Prop :=
  ∃ d, tiny k d ∧ holdsPrefix k f s p t (w-d)

noncomputable def offsetChance (t : L) :=
  𝔼 y, if approxHolds k f s p t (b i y - baseChange k i s) then (1:ℝ) else 0

def frequentAnswer (v : View k) : Prop :=
  f v = s ∧ ∃ j, 1 ≤ (m:ℝ) * offsetChance k f j s p b (p v)

variable (a : Option (Fin (dimension k))) (u : Carry.IndexAt k)

omit [∀ a, Nonempty (Y a)] in
theorem transport_frequent (X : Batch k) (h : frequentAnswer k f s p m b
    (transport k a u (save X))) :
    someMatch k (f ∘ transport k a u) s (fun Y ↦ p (transport k a u (save Y))) b m X := by
  obtain ⟨he,j,hj⟩ := h
  refine ⟨j,he,hj.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  apply Finset.expect_le_expect
  intro y _
  split
  next ht =>
    obtain ⟨d,hd,hp⟩ := ht
    rw [ite_eq_left (show tolerant k (f ∘ transport k a u) s
      (fun Y ↦ p (transport k a u (save Y))) (p (transport k a u (save X)))
      (b j y - baseChange k j s) from ⟨d,hd,transport_holds k f s p a u _ _ hp⟩)]
  split <;> norm_num

theorem possible_frequent_secure (hl : Hard depth) (B Q : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    {T : ℕ → Type} [∀ j, Fintype (T j)] (P : ∀ j, View j → T j)
    {W : ∀ j, LinesAt j → Type} [∀ j l, Fintype (W j l)] [∀ j l, Nonempty (W j l)]
    (Z : ∀ j l, W j l → Body j) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (possible j
      (fun t ↦ frequentAnswer j (F j) t (P j) (Q.eval j) (Z j))))) := by
  apply Fragile.possible_transfer
  intro A U
  let g := fun j ↦ transport j (A j) (U j)
  let obs := fun j (X : Batch j) ↦ P j (g j
    (storeTranscript (native j) (n := dimension j) (p := publicSamples j) X))
  have hg (j) : Fits j (F j ∘ g j) ((Fragile.transportBudget B).eval j) :=
    fun l ↦ Fragile.transport_bit j (A j) (U j) _ (hf j l)
  refine negligible_of_le ?_ (matching_secure hl (Fragile.transportBudget B) Q
    (fun j ↦ F j ∘ g j) hg obs Z)
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Finset.expect_le_expect
  intro t _
  apply Span.mono_E
  intro X
  split
  next h => rw [ite_eq_left (transport_frequent j (F j) t (P j) (Q.eval j) (Z j) (A j) (U j) X h)]
  split <;> norm_num

theorem solver_frequent_secure (hl : Hard depth) (B Q : Polynomial ℕ)
    (F : ∀ j, SignedSIS.Solver j) (hf : ∀ j, Fits j (signedPrefix j (F j)) (B.eval j))
    {T : ℕ → Type} [∀ j, Fintype (T j)] (P : ∀ j, View j → T j)
    {W : ∀ j, LinesAt j → Type} [∀ j l, Fintype (W j l)] [∀ j l, Nonempty (W j l)]
    (Z : ∀ j l, W j l → Body j) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (fun v ↦
      SignedSIS.Solves j v (F j v) ∧ ∃ l, 1 ≤ ((Q.eval j : ℕ) : ℝ) *
        offsetChance j (signedPrefix j (F j)) l (leg j (F j v)) (P j) (Z j) (P j v)))) := by
  refine negligible_of_le ?_ (possible_frequent_secure hl B Q
    (fun j ↦ signedPrefix j (F j)) hf P Z)
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Fragile.planted_mono
  exact fun v h ↦ ⟨F j v,h.1,rfl,h.2⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
