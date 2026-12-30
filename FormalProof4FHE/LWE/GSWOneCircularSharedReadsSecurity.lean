import FormalProof4FHE.LWE.GSWOneCircularThinBatchSecurity

/-! # Shared stored reads in the adaptive two-stage game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedReads
open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open GSWAccumulator GSWMasking GSWPublicKey
open GSWQuadraticPreimageGSW (StoredAdversary)
open Switch.Slice.Partial.Graph.Gates.Unread (loss Entries uses)
open FiniteBlock (Ordinary masking bias)
open Finset
open PublicChallenge (levels candidates post feed)
open TwoStage (delivered outputs success)
open Switch.Slice.Partial.Graph.Gates (inputs_used)
open ThinBatch (totalCost)
open Tangent.Clique.Direct.Reorder.Block.Fixed (expand total)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "Single" => StoredParity.Circuit.View k × StoredCiphertext (native k) (dimension k+1)
variable (χ : ProbComp (ZMod (modulus k)))
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) χ
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)
variable {σ : Type} (first : StoredParity.Circuit.View k → Bool × Bool × σ)
  (last : σ → StoredCiphertext (native k) (dimension k+1) → Bool)

/-! ## One set of stored reads for both candidate ciphertexts -/

theorem input (v : Single → Bool) (hv : v ∈ TwoStage.source k) :
    ∃ V : Entries N, V.card ≤ 1 ∧
      ∀ (t : Tape) (m : Bool), uses g pub (v ∘ delivered k m ∘ candidates k t) V := by
  rcases hv with ⟨u,hu,rfl⟩ | ⟨i,j,l,rfl⟩
  · obtain ⟨V,hv,he⟩ := Switch.Slice.Partial.Graph.Gates.Unread.input g pub hu
    exact ⟨V,hv,fun _ _ ↦ he⟩
  refine ⟨∅,by simp,?_⟩
  intro t m X Y h
  have he := PublicChallenge.public_eq k _ X Y h
  simp only [Function.comp_apply,delivered,candidates,he]

/-- After fixing the challenge coin, the selector and the actual guess
are two outputs of the same circuit on a key and one ciphertext. Their
stored reads work for either of the two candidate ciphertexts. -/
theorem footprint {b : ℕ} (hb : Builds (TwoStage.source k) (outputs k first last) b)
    (bit : Bool) :
    ∃ V : Entries N, V.card ≤ b+2 ∧
      ∀ t : Tape, uses g pub (success k first last bit ∘ candidates k t) V := by
  let msg (Y : Single) : Bool := if bit then (first Y.1).1 else (first Y.1).2.1
  let guess (Y : Single) : Bool := last (first Y.1).2.2 Y.2
  have hm : msg ∈ outputs k first last := by cases bit <;> simp [msg,outputs]
  have hg : guess ∈ outputs k first last := by simp [guess,outputs]
  obtain ⟨V,hv,lv,dv⟩ := inputs_used hb {msg,guess} (by
    intro u hu
    simp only [Finset.mem_coe,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact hm
    · exact hg)
  choose! B hB hr using fun v (h : v ∈ V) ↦ input k v (hv h)
  refine ⟨V.biUnion B,?_,?_⟩
  · have hc : V.card ≤ 2+b := lv.trans (Nat.add_le_add_right Finset.card_le_two _)
    refine (card_biUnion_le (s := V) (t := B)).trans ((sum_le_sum hB).trans ?_)
    simpa [add_comm] using hc
  intro t X Y h
  let x := candidates k t (storeTranscript g (p := pub) X)
  let y := candidates k t (storeTranscript g (p := pub) Y)
  have he (m : Bool) : ∀ u ∈ ({msg,guess} : Finset (Single → Bool)),
      u (delivered k m x) = u (delivered k m y) := by
    refine dv _ _ (fun v hV ↦ hr v hV t m X Y ⟨h.1,?_⟩)
    exact fun i j hi ↦ h.2 i j fun u z hz ↦ mem_biUnion.mpr ⟨v,hV,hi u z hz⟩
  change (bit == guess (delivered k (msg (delivered k false x)) x)) =
    (bit == guess (delivered k (msg (delivered k false y)) y))
  rw [he false msg (by simp),he _ guess (by simp)]

/-! ## Selecting a block after fixing both random tapes -/

variable {b d : ℕ} {ε : ℝ}

theorem reads (h : NativeSize.Limit k d (b+1))
    (hb : Builds (TwoStage.source k) (outputs k first last) b) (bit : Bool) (t : Tape) :
    NativeSize.Reads k d (success k first last bit ∘ candidates k t) := by
  obtain ⟨V,hv,hu⟩ := footprint k first last hb bit
  obtain ⟨A,ha,he⟩ := NativeSize.block k h V hv
  exact ⟨A,V,ha,he,hu t⟩

theorem compare (hl : Ordinary k χ d (totalCost k d (2*b+3)) ε)
    (h : NativeSize.Limit k d (b+1)) (hb : Builds (TwoStage.source k) (outputs k first last) b)
    (bit : Bool) :
    |score (feed k realView) (pureD (success k first last bit)) -
      score (feed k idealView) (pureD (success k first last bit))| ≤ loss k + ε := by
  rw [PublicChallenge.average,PublicChallenge.average,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun t _ ↦ ?_)
  have hg := TwoStage.gate k first last hb bit
  exact ThinBatch.read k χ hl (success k first last bit ∘ candidates k t)
    (fun e a B z ↦ ThinBatch.challenge_cost k e a B z t hg)
    (reads k first last h hb bit t)

/-! ## Averaging over the actual tapes and the challenge coin -/

theorem coins {I X : Type} [Fintype I] (C : ProbComp I) (F : X → ProbComp Bool)
    (K : I → X → ProbComp Bool) (P Q : ProbComp X) {a : ℝ}
    (he : ∀ x, evalDist (F x) = evalDist (C >>= fun i ↦ K i x))
    (hb : ∀ i, |score P (K i) - score Q (K i)| ≤ a) :
    |score P F - score Q F| ≤ a := by
  have hs (D : ProbComp X) :
      score D F = ∑ i, Pr[= i | C].toReal * score D (K i) := by
    unfold score
    rw [probOutput_congr (rfl : true = true) (evalDist_bind_congr' D he),
      probOutput_bind_bind_swap D]
    exact expand C (fun i ↦ D >>= K i)
  rw [hs,hs,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← one_mul a,← total C,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hb i) ENNReal.toReal_nonneg

/-- The stored read bound uses b+1 in the block condition. The gate
count for the actual simulation still includes two evaluations. -/
theorem indCPA {b d : ℕ} {ε : ℝ} (hl : Ordinary k χ d (totalCost k d (2*b+3)) ε)
    (h : NativeSize.Limit k d (b+1)) (A : Attack) (ha : TwoStage.Bounded k A b) :
    bias k χ A ≤ loss k + ε + masking k := by
  refine FiniteBlock.to_ideal k χ A ?_
  rw [PublicChallenge.score_eq,PublicChallenge.score_eq]
  obtain ⟨I,J,hI,hJ,p,r,first,last,hp,hr,hb⟩ := ha
  let C : ProbComp (Bool × I × J) := do
    let bit ← $ᵗ Bool
    let i ← p
    let j ← r
    return (bit,i,j)
  let result (z : Bool × I × J) := success k (first z.2.1) (last z.2.2) z.1
  refine coins C (post k A) (fun z ↦ pureD (result z)) _ _ ?_
    (fun z ↦ compare k χ _ _ hl h (hb z.2.1 z.2.2) z.1)
  intro Y
  simp only [post,C,bind_assoc,LawfulMonad.pure_bind]
  refine evalDist_bind_congr' _ fun bit ↦ ?_
  refine (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (hp Y.1) _).trans ?_
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
  refine evalDist_bind_congr' _ fun i ↦ ?_
  refine (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (hr _ _) _).trans ?_
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    result,success]

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedReads
