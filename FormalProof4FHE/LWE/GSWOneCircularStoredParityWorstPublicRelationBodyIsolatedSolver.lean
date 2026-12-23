import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodyCount

/-! # Native SIS hardness on isolated completions of the genuine key -/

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

variable (p : Partition k)
local notation "coins" => ($ᵗ Padding k)
local notation "seeds" => ($ᵗ Seeds k)

abbrev Strategy := Secret k → Batch k → Label k → Solver k
variable (F : Strategy k)

def hit (X : Batch k) (a : Label k) (C : Challenge k) := solves k C (F s X a C)

def accepts (H : Seeds k) (A : Padding k) (X : Batch k) :=
  unique k p (flags k X) H ∧ hit k s F (visible k X)
    (p (flags k X)).1 (instanceOf k s X H A)

noncomputable def rateAt :=
  expectation seeds fun H ↦ expectation coins fun A ↦
    expectation (key s) fun X ↦ if accepts k s p F H A X then (1:ℝ) else 0

noncomputable def rate :=
  expectation ($ᵗ Secret k) fun t ↦ rateAt k t p F

theorem bound {r : ℝ} (h : ∀ X a, score k (F s X a) ≤ r) :
    rateAt k s p F ≤ 2*r + slack k := by
  let L := fun H A X u ↦ if passed k s p X (hit k s F (visible k X)) H A u then (1:ℝ) else 0
  refine le_trans (b := (expectation seeds fun H ↦ expectation coins fun A ↦
    expectation (key s) fun X ↦ expectation ($ᵗ Flags k) (L H A X)) + slack k) ?_ ?_
  · rw [← expectation_const seeds (slack k),← expectation_add]
    apply Span.mono_E
    intro H
    rw [← expectation_const coins (slack k),← expectation_add]
    apply Span.mono_E
    intro A
    have hv (X : Batch k) (u : Flags k) : visible k (write k X u) = visible k X :=
      overwrite k X u _
    have ha (X : Batch k) (u : Flags k) : accepts k s p F H A (write k X u) =
        passed k s p X (hit k s F (visible k X)) H A u := by
      simp only [accepts,read_write,instanceOf,syndrome_write,hv,passed,target]
    simpa only [L,ha] using resample k s (accepts k s p F H A)
  refine add_le_add_left ?_ _
  have he (H) : (expectation coins fun A ↦
      expectation (key s) fun X ↦ expectation ($ᵗ Flags k) (L H A X)) =
      expectation (key s) fun X ↦ expectation coins fun A ↦
        expectation ($ᵗ Flags k) (L H A X) := swap _ _ _
  simp_rw [he]
  rw [swap seeds (key s)]
  conv_rhs => rw [← expectation_const (key s) (2*r)]
  exact Span.mono_E _ fun X ↦ flag_bound k s p X (hit k s F (visible k X)) (h _)

theorem fixing :
    ∃ a : Secret k × Batch k × Label k, rate k p F ≤
      2 * score k (F a.1 a.2.1 a.2.2) + slack k := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun b : Secret k × Batch k × Label k ↦ score k (F b.1 b.2.1 b.2.2)) Finset.univ_nonempty
  refine ⟨a,?_⟩
  unfold rate
  rw [← expectation_const ($ᵗ Secret k) (2 * score k (F a.1 a.2.1 a.2.2) + slack k)]
  exact Span.mono_E _ fun t ↦ bound k t p F (fun X l ↦ ha (t,X,l) (Finset.mem_univ _))

theorem secure (hl : Hard dimension) (P : ∀ n, Partition n) (B : Polynomial ℕ)
    (G : ∀ n, Strategy n) (hg : ∀ n u X a, fits n (G n u X a) (B.eval n)) :
    negligible (fun n ↦ ENNReal.ofReal (rate n (P n) (G n))) := by
  choose a h using fun n ↦ fixing n (P n) (G n)
  have hs := sis_of_binary hl B (fun n ↦ G n (a n).1 (a n).2.1 (a n).2.2)
    (fun n ↦ hg n _ _ _)
  refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add hs hs) slack_small)
  intro n
  exact ENNReal.ofReal_le_ofReal (by rw [← two_mul]; exact h n)


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
