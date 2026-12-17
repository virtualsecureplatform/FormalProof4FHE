import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixLeaders

/-! # Simultaneous fixed points on a single linear transcript -/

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
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic



open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)


variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)


open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

variable {l : ℕ} (tag : Secret k → Fin l → Bool) (m : ℕ)
variable (A : Table k) (b : Record k → Body k)


def taggedCode (t : Secret k) := (shortRecord k t C,tag t)

def matchesTape (t : Secret k) : Prop :=
  central k t C ∧ relevant k f Q t (save (A,b (counts k C t))) = t

noncomputable def peers :=
  ahead (taggedCode k C tag) (matchesTape k f C Q A b) (fun t ↦ genuineRate k f t) s

def shared : Prop := matchesTape k f C Q A b s ∧ m ≤ (peers k f s C Q tag A b).card

theorem ahead_mem {X Y : Type} [Fintype X] (code : X → Y) (ok : X → Prop)
    (p : X → ℝ) (x t : X) (h : t ∈ ahead code ok p x) :
    ok t ∧ code t = code x ∧ p x ≤ p t := (Finset.mem_filter.mp h).2

theorem peer_facts (h : shared k f s C Q tag m A b) (t : Secret k)
    (ht : t ∈ peers k f s C Q tag A b) :
    tag t = tag s ∧ counts k C t = counts k C s ∧
    genuineRate k f s ≤ genuineRate k f t ∧ belowQuota k f t Q ∧
    f (save (A,b (counts k C s) + sig t)) = t := by
  obtain ⟨⟨hc,he⟩,hcode,hp⟩ := ahead_mem _ _ _ _ _ ht
  have hy := recover_record k t C s hc h.1.1 (congrArg Prod.fst hcode)
  rw [relevant_at,put_save,hy] at he
  exact ⟨congrArg Prod.snd hcode,hy,hp,he⟩

theorem shared_public (h : shared k f s C Q tag m A b) (t : Secret k)
    (ht : t ∈ peers k f s C Q tag A b) (j : Fin M) (hj : publicOnly k j = true) :
    (b (counts k C t) + sig t) j = (b (counts k C s) + sig s) j := by
  have he := (peer_facts k f s C Q tag m A b h t ht).2.1
  rw [he,Pi.add_apply,Pi.add_apply,Selective.public_zero k t j hj,
    Selective.public_zero k s j hj]

def room (j a r : ℕ) := 2^a * r * quota j ≤ 2^(dimension j)

noncomputable def sharedFraction :=
  expectation secrets fun t ↦ if shared k f t C Q tag m A b then (1:ℝ) else 0

noncomputable def tapeRate :=
  expectation secrets fun t ↦
    if relevant k f Q t (save (A,b (counts k C t))) = t then (1:ℝ) else 0

theorem shared_le : sharedFraction k f C Q tag m A b ≤ tapeRate k f C Q A b := by
  apply Span.mono_E
  intro t
  unfold shared matchesTape
  split_ifs <;> grind

theorem tagged_tape_bound (hk : 1 ≤ k) (hr : room k l m) :
    tapeRate k f C Q A b ≤ sharedFraction k f C Q tag m A b +
      ((D:ℝ)+1)*(2*(1/2:ℝ)^k) + (1/2:ℝ)^k := by
  have hm : Fintype.card (ShortRecord k × (Fin l → Bool)) * m * 2^k ≤ 2^N := by
    rw [Fintype.card_prod,band_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    unfold room quota at hr
    exact le_trans (le_of_eq (by ring)) hr
  have hl := leaders_rare k (taggedCode k C tag) (matchesTape k f C Q A b)
    (fun t ↦ genuineRate k f t) m hm
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (center_bound k C hk)) hl)
  unfold sharedFraction outsideRate
  rw [← expectation_add,← expectation_add]
  apply Span.mono_E
  intro t
  simp only [shared,leaders,peers,matchesTape]
  split_ifs <;> grind

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
