import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodyReplay

/-! # Reduction to a unique completion on an ordinary uniform SIS input -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

open ErrorBits (parity parity_val)
local notation "vec" => Fin pub → R

open PublicRelation.System (Algorithm complete FitsAll complete_gates)
variable (p : Partition k)

def promise (Z : Batch k) (a : Label k) (C : Challenge k) :=
  ∃ X, compatible k s p Z a C X ∧ unique k p (flags k X) ((assemble k).symm C).1

theorem promise_true (X : Batch k) (H : Seeds k) (A : Padding k)
    (hu : unique k p (flags k X) H) :
    promise k s p (visible k X) (p (flags k X)).1 (instanceOf k s X H A) := by
  refine ⟨X,?_⟩
  simp only [compatible,instanceOf,Equiv.symm_apply_apply,hu,and_self]

variable (G : Algorithm k)

noncomputable def guarded : Strategy k := fun t Z a C ↦
  if promise k t p Z a C then replay k p G t Z a C else 0

theorem guarded_eq : rate k p (guarded k p G) = rate k p (replay k p G) := by
  have he (t H A X) : accepts k t p (guarded k p G) H A X =
      accepts k t p (replay k p G) H A X := by
    by_cases h : unique k p (flags k X) H
    · simp only [accepts,hit,guarded,ite_eq_left (promise_true k t p X H A h)]
    simp only [accepts,h,false_and]
  simp only [rate,rateAt,he]

theorem matrix_bound (f : Guess k) :
    ∃ (t : Secret k) (Z : Batch k) (a : Label k),
      wins k f ≤ 4 * score k (guarded k p (complete k f) t Z a) + 2 * slack k := by
  obtain ⟨⟨t,Z,a⟩,h⟩ := fixing k p (guarded k p (complete k f))
  rw [guarded_eq] at h
  refine ⟨t,Z,a,?_⟩
  linarith only [replay_lower k p f,h]

def ReplayHard (P : ∀ n, Partition n) :=
  ∀ (B : Polynomial ℕ) (F : ∀ n, Algorithm n), (∀ n, FitsAll n (F n) (B.eval n)) →
    negligible (fun n ↦ ENNReal.ofReal (rate n (P n) (replay n (P n) (F n))))

theorem circular_iff_replay (hl : Hard dimension) (P : ∀ n, Partition n) :
    Circular ↔ ReplayHard P := by
  constructor
  · intro hc B F hf
    exact negligible_of_le (fun n ↦ ENNReal.ofReal_le_ofReal (replay_upper n _ _))
      ((BodyBit.circular_iff_full hl).mp hc B F hf)
  intro h
  apply (circular_iff_oneWay hl).mpr
  intro B F hf
  have ha := h (System.cost B) (fun n ↦ complete n (F n)) (fun n ↦ complete_gates n _ B (hf n))
  refine negligible_of_le ?_ (negligible_ofReal_add ha ha)
  intro n
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul]
  exact replay_lower n _ _


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
