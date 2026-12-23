import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountQuiet

/-! # Successful prefixes on a fixed signed SIS matrix -/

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

def holdsPrefix (t : L) (b : Body k) : Prop :=
  ∃ Z : Batch k, quiet k Z ∧ Z.2 - binaryEmbed s ᵥ* Z.1 = b ∧
    ∀ v, p v = t → f v = s → p (moveView k Z v) = t ∧ f (moveView k Z v) = s

def shortLine (t : L) : Prop :=
  ∃ C : Finset (lineGroup k i), C.card ≤ m ∧ ∀ x : lineGroup k i, ∃ y ∈ C,
    holdsPrefix k f s p t (↑x - (y : Body k))

def shortAnswer (v : View k) : Prop :=
  f v = s ∧ ∃ j, shortLine k f j s p m (p v)

variable (a : Option (Fin (dimension k))) (u : Carry.IndexAt k)


theorem transport_holds (t : L) (b : Body k) (h : holdsPrefix k f s p t b) :
    protects k (f ∘ (transport k a u)) s (fun X ↦ p ((transport k a u) (save X))) t b := by
  obtain ⟨Z,hz,he,hp⟩ := h
  refine ⟨Z.1,fun X hx hs ↦ ?_⟩
  have hu := hp ((transport k a u) (save X)) hx hs
  have eq : phaseMove k s Z.1 b X = X + Z := by
    refine Prod.ext rfl ?_
    simp only [phaseMove,Prod.snd_add,← he]
    abel
  simpa only [Function.comp_apply,eq,move_transport k Z hz] using hu

theorem transport_light (X : Batch k) (h : shortAnswer k f s p m ((transport k a u) (save X))) :
    someLight k (f ∘ (transport k a u)) s (fun Y ↦ p ((transport k a u) (save Y))) (lineGroup k) m X := by
  obtain ⟨he,j,C,hc,hr⟩ := h
  refine ⟨j,he,C,hc,fun x ↦ ?_⟩
  obtain ⟨y,hy,ht⟩ := hr x
  exact ⟨y,hy,transport_holds k f s p a u _ _ ht⟩

theorem possible_short_secure (hl : Hard depth) (B Q : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    {T : ℕ → Type} [∀ j, Fintype (T j)] (P : ∀ j, View j → T j) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (possible j
      (fun t ↦ shortAnswer j (F j) t (P j) (Q.eval j))))) := by
  apply Fragile.possible_transfer
  intro A U
  let g := fun j ↦ transport j (A j) (U j)
  let obs := fun j (X : Batch j) ↦ P j (g j
    (storeTranscript (native j) (n := dimension j) (p := publicSamples j) X))
  have hg (j) : Fits j (F j ∘ g j) ((Fragile.transportBudget B).eval j) :=
    fun l ↦ Fragile.transport_bit j (A j) (U j) _ (hf j l)
  refine negligible_of_le ?_ (light_secure hl (Fragile.transportBudget B) Q
    (fun j ↦ F j ∘ g j) hg obs lineGroup line_contains)
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Finset.expect_le_expect
  intro t _
  apply Span.mono_E
  intro X
  split
  next h => rw [ite_eq_left (transport_light j (F j) t (P j) (Q.eval j) (A j) (U j) X h)]
  split <;> norm_num

theorem solver_short_secure (hl : Hard depth) (B Q : Polynomial ℕ)
    (F : ∀ j, SignedSIS.Solver j) (hf : ∀ j, Fits j (signedPrefix j (F j)) (B.eval j))
    {T : ℕ → Type} [∀ j, Fintype (T j)] (P : ∀ j, View j → T j) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (fun v ↦
      SignedSIS.Solves j v (F j v) ∧ ∃ l, shortLine j (signedPrefix j (F j)) l
        (leg j (F j v)) (P j) (Q.eval j) (P j v)))) := by
  refine negligible_of_le ?_ (possible_short_secure hl B Q (fun j ↦ signedPrefix j (F j)) hf P)
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Fragile.planted_mono
  exact fun v h ↦ ⟨F j v,h.1,rfl,h.2⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
