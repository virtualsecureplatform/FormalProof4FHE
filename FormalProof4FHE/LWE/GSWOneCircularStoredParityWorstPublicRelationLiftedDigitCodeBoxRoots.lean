import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeBoxPairs

/-! # Many independent directions through almost every member of a dense set -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Digits.Feedback (step)
open Filter
local notation "Blocks" => List (Finset (Fin N))
local notation "BitsN" => Secret k
local notation "allCount" => Fintype.card (Secret k)
variable (B : Finset (Fin (dimension k)))

noncomputable def richBox (r : ℕ) : Blocks → Finset (Secret k) → BitsN → Prop
  | [], S, s => s ∈ S
  | A :: rest, S, s =>
    2^r < (Finset.univ.filter fun w : ↥A → Bool ↦ ¬unchanged k A w ∧
      richBox r rest (overlapSet k A S w) s).card

noncomputable def poorRoots (r : ℕ) (blocks : Blocks) (S : Finset (Secret k)) :=
  S.filter fun s ↦ ¬richBox k r blocks S s

variable (r : ℕ) (bs : List (Finset (Fin (dimension k)))) (S : Finset (Secret k))

theorem poor_choices (s : BitsN) (hs : s ∈ poorRoots k r (B :: bs) S) :
    (Finset.univ.filter fun w : ↥B → Bool ↦
      richBox k r bs (overlapSet k B S w) s).card ≤ 2^(r+1) := by
  have h := (Finset.mem_filter.mp hs).2
  rw [richBox,not_lt] at h
  let G := Finset.univ.filter fun w : ↥B → Bool ↦ ¬unchanged k B w ∧
    richBox k r bs (overlapSet k B S w) s
  have hg : G.card ≤ 2^r := h
  have hu : (Finset.univ.filter fun w : ↥B → Bool ↦
      richBox k r bs (overlapSet k B S w) s) ⊆ insert (fun _ ↦ false) G := by
    intro w hw
    by_cases he : unchanged k B w
    · exact Finset.mem_insert.mpr (Or.inl he)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,he,(Finset.mem_filter.mp hw).2⟩))
  refine (Finset.card_le_card hu).trans ((Finset.card_insert_le _ _).trans ?_)
  have hp : 0 < 2^r := by positivity
  rw [pow_succ]
  omega

theorem poor_split (w : ↥B → Bool) :
    (overlapSet k B (poorRoots k r (B :: bs) S) w).card ≤
      (poorRoots k r bs (overlapSet k B S w)).card +
      ((poorRoots k r (B :: bs) S).filter (richBox k r bs (overlapSet k B S w))).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro s hs
  obtain ⟨hs,hu⟩ := Finset.mem_filter.mp hs
  by_cases hr : richBox k r bs (overlapSet k B S w) s
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,hr⟩)
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp hu).1⟩,hr⟩)

theorem poor_sum :
    (∑ w, ((poorRoots k r (B :: bs) S).filter
      (richBox k r bs (overlapSet k B S w))).card) ≤
      (poorRoots k r (B :: bs) S).card * 2^(r+1) := by
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s hs
  simp only [one_mul,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  exact poor_choices k B r bs S s hs

theorem poor_arithmetic (x n a b c : ℝ) (hn : 0 < n) (ha : 0 < a) (hc : 0 < c)
    (hb : 2*a*c ≤ b) (h : b*x^2 ≤ n*(b*(n/(2*a^2)) + x*c)) : x*a ≤ n := by
  by_contra! he
  have hx : 0 < x := pos_of_mul_pos_left (hn.trans he) ha.le
  have hp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h1 : n*c < b*x/2 := by nlinarith [mul_lt_mul_of_pos_right he hc,
    mul_le_mul_of_nonneg_right hb hx.le]
  have h2 : n*(b*(n/(2*a^2))) < b*x^2/2 := by
    field_simp
    nlinarith [pow_lt_pow_left₀ he hn.le (by decide : 2 ≠ 0)]
  nlinarith [mul_lt_mul_of_pos_right h1 hx]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
