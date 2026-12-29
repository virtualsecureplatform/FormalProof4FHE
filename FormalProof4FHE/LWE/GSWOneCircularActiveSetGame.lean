import FormalProof4FHE.LWE.GSWOneCircularActiveSetExchange

/-! # Removing only products whose two chosen entries are both one -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveSet
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open NativePublic (run)
open NativeParity (offset offset_run)
open OuterLWE (value Close)
open IntervalCover (noise)
open IntervalDepth (law real_law zero_law)
open NativeWord (ones penalty penalty_le penalty_large)
open NativeSpread (negBits)
open FreeSet (aux amount)
open DigitSlice (Observers)
open IntervalFifteen (center remainder offset_center price)

/-! ## The exact offset removed on a set of active pairs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "q" => modulus k
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "mark" => stamp (native k) (publicSamples k)
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "Bl" => gadgetBlock k
local notation "raw" F:arg => liftObserver (native k) (dimension k) (publicSamples k) F
local notation "µ" => noise k

local notation "m" => FreeSet.amount k

def remove (A : Rows) : Y := SparseClique.shift k (fun _ ↦ true) A

theorem public_row (A : Rows) (i : Fin pub) :
    remove k A (publicColumn g (n := N) (p := pub) i) = 0 := SparseClique.fixed_public k _ _ i

theorem direct (A : Rows) (i : I) (l : Fin (native k).levels) :
    remove k A (levelRow k (i,0) l) = 0 := SparseClique.fixed_first k _ _ i l

theorem pair (A : Rows) (i j : I) (l : Fin (native k).levels) :
    remove k A (levelRow k (i,j.succ) l) =
      if i ≠ j ∧ i ∈ A ∧ j ∈ A then -((2:ZMod q)^l.val) else 0 := by
  simp [remove,SparseClique.pair,SparseClique.sign]

theorem signal_eq (s : Ks) (A : Rows) (ha : A ∈ picks m s) :
    remainder k s (FreeSet.move A s) = remove k A := by
  unfold IntervalFifteen.remainder remove SparseClique.shift
  apply congrArg (fun v ↦ Bl *ᵥ SparseClique.cross k v)
  funext i
  by_cases hi : i ∈ A
  · have hx := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp ha).1 hi)).2
    simp [FreeSet.move,FreshSphere.flip,hi,binaryEmbed,hx,SparseClique.direction,SparseClique.sign]
  simp [FreeSet.move,FreshSphere.flip,hi,SparseClique.direction,binaryEmbed]

noncomputable def reduced (F : offer) (s : Ks) (A : Rows) :=
  value k µ F s (0,signal s - remove k A)

theorem identity (F : offer) (s : Ks) (A : Rows) (ha : A ∈ picks m s) :
    reduced k F s A = value k µ F s (center k (FreeSet.move A s)) := by
  rw [reduced,← signal_eq k s A ha,← offset_center]
  exact (offset_run µ s (center k (FreeSet.move A s)) (raw F)).symm

theorem empty (F : offer) (s : Ks) :
    reduced k F s ∅ = law k µ mark s F := by
  have hh : remove k ∅ = 0 := by
    refine funext fun c ↦ ?_
    refine NativePad.columns k (P := fun j ↦ remove k ∅ j = 0) (public_row k ∅) ?_ c
    intro i r l
    cases r using Fin.cases
    · exact direct k ∅ i l
    simp [pair]
  rw [reduced,hh,sub_zero,IntervalDepth.real_signal]
  rfl

end

/-! ## Projection bound at centers with enough zero positions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "D₀" => aux k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

local notation "m" => FreeSet.amount k
local notation "K" => (k+1)
local notation "h₀" => (k+1)^2

theorem enough (hk : FreeSet.Ready k) : m ≤ h₀ ∧ 3*(h₀+k) ≤ N := by
  have h : m ≤ k := hk.2.2.trans (Nat.le_of_lt_succ (Nat.log_lt_self 2 (Nat.succ_ne_zero k)))
  have hu : K ≤ h₀ := Nat.le_self_pow (by decide) _
  refine ⟨by omega,?_⟩
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  have hl : 3 ≤ K^3 := le_trans (by decide : 3 ≤ 3^3)
    (Nat.pow_le_pow_left (by have := hk.1; omega) _)
  rw [show K^5 = K^3 * K^2 by ring]
  nlinarith only [hu,Nat.mul_le_mul_right h₀ hl]

theorem number (hk : FreeSet.Ready k) (t : Ks) (ht : h₀ ≤ N-((ones t).card + m)) :
    K^m ≤ (holes m t).card := by
  rw [holes,Finset.card_powersetCard,partition]
  apply FreshSphere.choose_lower
  have hm : m ≤ K := hk.2.2.trans (Nat.log_lt_self 2 (Nat.succ_ne_zero k)).le
  have hs : m*K ≤ h₀ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hm
  omega

theorem subtype_mean {ι : Type} (A : Finset ι) (f : ι → ℝ) :
    (𝔼 i ∈ A, f i) = 𝔼 i : A, f i.val := by
  rw [Finset.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Finset.sum_coe_sort,
    Fintype.card_coe]

theorem at_center (hk : FreeSet.Ready k) (F : offer) {ε : ℝ} (hc : Close k µ F D₀ ε)
    (t : Ks) (ht : h₀ ≤ N-((ones t).card + m)) :
    (𝔼 A ∈ holes m t, |reduced k F (FreeSet.move A t) A - score idealView F|) ≤ price k ε := by
  let U := holes m t
  have hu := number k hk t ht
  have hn : U.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hu)
  let _ : Nonempty U := hn.to_subtype
  have he := FreeSet.energy k («S» := U) t
    (fun _ hv ↦ (Finset.mem_powersetCard.mp hv).2) ((FreeSet.capacity k hk.2.1).trans hu)
  have hh := ProjectedBatch.translated_bound k µ _ _ he F hc (fun _ ↦ center k t)
  rw [subtype_mean]
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) hh
  intro A _
  have hp := (flip_iff m t A.val).mpr A.property
  have hi : FreeSet.move A.val (FreeSet.move A.val t) = t :=
    (FreeSet.move A.val).symm_apply_apply t
  rw [identity k F _ _ hp,hi]
  rfl

end

/-! ## The exact partial-key experiment with unmodified public rows -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Rows" => Finset (Fin (dimension k))
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "µ" => noise k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

local notation "m" => FreeSet.amount k
local notation "h₀" => (k+1)^2

/-- Uniformly select a set of active positions. On a secret outside
the eligible range, return the empty set and leave the key unchanged. -/
noncomputable def choose (s : Ks) : ProbComp (Rows) :=
  if h : eligible m h₀ s then
    let _ : Nonempty (picks m s) := (Finset.powersetCard_nonempty.mpr h.1).to_subtype
    Subtype.val <$> ($ᵗ (↥(picks m s)))
  else pure ∅

theorem chosen (s : Ks) (f : Ks → Rows → ℝ) :
    expectation (choose k s) (f s) = collect m h₀ f s := by
  unfold choose collect
  split
  next h =>
    let _ : Nonempty (picks m s) := (Finset.powersetCard_nonempty.mpr h.1).to_subtype
    rw [subtype_mean]
    simp only [map_eq_bind_pure_comp,Function.comp_def,Span.bind_E,expectation_pure,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  · rw [expectation_pure]

theorem belongs (s : Ks) {A : Rows} (ha : A ∈ support (choose k s)) :
    A = ∅ ∨ A ∈ picks m s := by
  unfold choose at ha
  split at ha
  · simp only [support_map,Set.mem_image] at ha
    obtain ⟨x,_,rfl⟩ := ha
    exact Or.inr x.property
  exact Or.inl (by simpa using ha)

local notation "Change" => Finset (Fin (dimension k)) → Affine.Body k

noncomputable def sample (z : Change) : ProbComp (view) := do
  let s ← $ᵗ (Ks)
  let A ← choose k s
  let X ← Tangent.Twin.fixed µ M s
  return storeTranscript g (p := pub) (X + (0,signal s - z A))

theorem sample_score (z : Change) (F : offer) :
    score (sample k z) F =
      𝔼 s, expectation (choose k s) (fun A ↦ value k µ F s (0,signal s - z A)) := by
  simp only [score,sample,value,run,liftObserver,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem same (F : offer) : score (sample k 0) F = score realView F := by
  rw [sample_score,real_law]
  simp only [Pi.zero_apply,sub_zero,expectation_const,IntervalDepth.real_signal]
  rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.ActiveSet
