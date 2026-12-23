import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeBoxGame

/-! # Distinct successful vertices through the sampled secret on disjoint blocks -/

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

def alignedBox (bs : Blocks) (s : BitsN) (F : (Fin bs.length → Bool) → BitsN) :=
  (∀ i, (∀ A ∈ bs, i ∉ A) → ∀ x, F x i = s i) ∧
  (∀ j : Fin bs.length, ∀ i ∈ bs.get j, ∀ x y, x j = y j → F x i = F y i) ∧
  (∀ j : Fin bs.length, ∃ i ∈ bs.get j, ∀ x, F x i = xor (s i) (x j))

theorem aligned_injective (bs : Blocks) (s : BitsN) (F : (Fin bs.length → Bool) → BitsN)
    (h : alignedBox k bs s F) : Function.Injective F := by
  intro x y he
  funext j
  obtain ⟨i,_,hi⟩ := h.2.2 j
  have hc := congrFun he i
  rw [hi,hi] at hc
  cases hu : s i <;> simpa [hu] using hc

theorem box_vertices (r : ℕ) (bs : Blocks) (S : Finset (Secret k)) (s : BitsN)
    (hd : bs.Pairwise Disjoint) (h : richBox k r bs S s) :
    ∃ F : (Fin bs.length → Bool) → BitsN, F (fun _ ↦ false) = s ∧
      (∀ x, F x ∈ S) ∧ alignedBox k bs s F := by
  induction bs generalizing S with
  | nil =>
    refine ⟨fun _ ↦ s,rfl,fun _ ↦ rich_mem k _ _ _ _ h,fun _ _ _ ↦ rfl,?_,?_⟩ <;>
      intro j <;> exact Fin.elim0 j
  | cons A rest ih =>
    rw [richBox] at h
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    obtain ⟨hn,hr⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨ha,hd⟩ := List.pairwise_cons.mp hd
    obtain ⟨G,hg,hm,ho,hc,hp⟩ := ih _ hd hr
    let F := fun x : Fin (rest.length+1) → Bool ↦
      if x 0 then toggleBlock k A w (G (x ∘ Fin.succ)) else G (x ∘ Fin.succ)
    have hs (i : Fin N) (hi : i ∈ A) (x : Fin rest.length → Bool) : G x i = s i :=
      ho i (fun b hb ↦ Finset.disjoint_left.mp (ha b hb) hi) x
    have he (i : Fin N) (hi : i ∉ A) (x : Fin (rest.length+1) → Bool) :
        F x i = G (x ∘ Fin.succ) i := by
      unfold F
      split
      · exact toggle_out k A w _ _ hi
      rfl
    refine ⟨F,hg,?_,?_,?_,?_⟩
    · intro x
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (hm (x ∘ Fin.succ))
      unfold F
      split <;> assumption
    · intro i hi x
      rw [he i (hi A List.mem_cons_self)]
      exact ho i (fun b hb ↦ hi b (List.mem_cons_of_mem _ hb)) _
    · intro j
      cases j using Fin.cases with
      | zero =>
        intro i hi x y hxy
        change i ∈ A at hi
        simp only [F,hxy]
        split
        · simp only [toggleBlock,hs i hi]
        exact (hs i hi _).trans (hs i hi _).symm
      | succ j =>
        intro i hi x y hxy
        change i ∈ rest.get j at hi
        have hn : i ∉ A := Finset.disjoint_right.mp (ha _ (List.get_mem _ _)) hi
        rw [he i hn,he i hn]
        exact hc j i hi _ _ hxy
    · intro j
      cases j using Fin.cases with
      | zero =>
        obtain ⟨i,hi,hw'⟩ := toggle_diff k A w hn
        refine ⟨i,hi,?_⟩
        intro x
        have ht := hw' (G (x ∘ Fin.succ))
        rw [hs i hi] at ht
        unfold F
        split
        next hx =>
          rw [hx]
          cases h1 : s i <;> cases h2 : toggleBlock k A w (G (x ∘ Fin.succ)) i <;>
            simp_all only [Bool.xor_true,Bool.not_false,Bool.not_true,ne_eq,not_true_eq_false]
        next hx => simp [hx,hs i hi]
      | succ j =>
        obtain ⟨i,hi,hv⟩ := hp j
        have hn : i ∉ A := Finset.disjoint_right.mp (ha _ (List.get_mem _ _)) hi
        exact ⟨i,hi,fun x ↦ (he i hn x).trans (hv _)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
