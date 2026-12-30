import FormalProof4FHE.LWE.GSWOneCircularPublicChallengeCircuit

/-! # Separating control reads from public challenge preparation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PublicChallenge
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open GSWAccumulator GSWMasking GSWPublicKey
open GSWQuadraticPreimageGSW (StoredAdversary)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Switch.Slice.Partial.Graph.Gates.Unread (loss Entries uses visible)
open FiniteBlock (Ordinary work masking bias)
open Finset

/-! ## Encryption does not read any control mask -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Obs" => HelperEntropy.Observation k
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
variable (χ : ProbComp (ZMod (modulus k)))

theorem public_eq (V : Entries N) (X Y : Obs) (hv : visible g pub V X Y) :
    (storeTranscript g (p := pub) X).1 = (storeTranscript g (p := pub) Y).1 := by
  have ha : (fun i j ↦ X.1 i (publicColumn g (n := N) (p := pub) j)) =
      (fun i j ↦ Y.1 i (publicColumn g (n := N) (p := pub) j)) := by
    funext i j
    exact hv.2 i _ fun u z hz ↦ by simp [publicColumn,Switch.tag] at hz
  simp only [storeTranscript,ha,hv.1]

theorem input (t : Tape) (v : Input → Bool) (hv : v ∈ inputs k) :
    ∃ V : Entries N, V.card ≤ 1 ∧ uses g pub (v ∘ candidates k t) V := by
  rcases hv with ⟨f,hf,rfl⟩ | ⟨i,l,rfl⟩
  · exact Switch.Slice.Partial.Graph.Gates.Unread.input g pub hf
  refine ⟨∅,by simp,?_⟩
  intro X Y h
  have he := public_eq k _ X Y h
  simp only [Function.comp_apply,candidates,entry,he]

theorem reads (t : Tape) {b d : ℕ} (h : NativeSize.Limit k d b)
    {f : Input → Bool} (hf : Builds (inputs k) {f} b) :
    NativeSize.Reads k d (f ∘ candidates k t) := by
  obtain ⟨V,hv,lv,dv⟩ :=
    Switch.Slice.Partial.Graph.Gates.inputs_used hf {f} (by simp)
  choose! B hb hr using fun v (h : v ∈ V) ↦ input k t v (hv h)
  have hs : (V.biUnion B).card ≤ b+1 := by
    refine (card_biUnion_le (s := V) (t := B)).trans ((sum_le_sum hb).trans ?_)
    simpa [add_comm] using lv
  obtain ⟨A,ha,he⟩ := NativeSize.block k h _ hs
  refine ⟨A,V.biUnion B,ha,he,?_⟩
  intro X Y hXY
  refine dv _ _ (fun v hV ↦ hr v hV X Y ⟨hXY.1,?_⟩) f (by simp)
  exact fun i j hi ↦ hXY.2 i j fun u z hz ↦ mem_biUnion.mpr ⟨v,hV,hi u z hz⟩

end

/-! ## Applying the fixed block to the actual interactive experiment -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "view" => StoredParity.Circuit.View k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
variable (χ : ProbComp (ZMod (modulus k)))
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) χ
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)

def feed (P : ProbComp (view)) : ProbComp (Input) := do
  let t ← $ᵗ Tape
  let X ← P
  return candidates k t X

theorem score_eq (P : ProbComp (view)) (A : Attack) :
    score P (challenge g N pub A) = score (feed k P) (post k A) := by
  unfold score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  refine (evalDist_bind_congr' P (law k A)).trans ?_
  simp only [feed,bind_assoc,LawfulMonad.pure_bind]
  rw [evalDist_bind_bind_swap]

theorem average (P : ProbComp (view)) (f : Input → Bool) :
    score (feed k P) (pureD f) =
      𝔼 t : Tape, score P (fun X ↦ pure (f (candidates k t X))) := by
  simp only [score,feed,bind_assoc,LawfulMonad.pure_bind,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]

theorem compare {d b : ℕ} {ε : ℝ} (hl : Ordinary k χ d (work k (extra k+b)) ε)
    (hb : NativeSize.Limit k d b) (f : Input → Bool) (hf : Builds (inputs k) {f} b) :
    |score (feed k realView) (pureD f) - score (feed k idealView) (pureD f)| ≤
      loss k + ε := by
  rw [average,average,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun t _ ↦ ?_)
  exact FiniteBlock.read k χ _ hl _ (composed k t hf) (reads k t hb hf)

/-- The block condition charges the test circuit alone. Public-key
encryption costs extra gates in the reduction to ordinary binary LWE. -/
theorem indCPA {d b : ℕ} {ε : ℝ} (hl : Ordinary k χ d (work k (extra k+b)) ε)
    (hd : 0 < d) (hu : d ≤ (k+1)^5) (hb : b * (2*d) < (k+1)^15)
    (A : Attack) (hf : Fits k A b) :
    bias k χ A ≤ loss k + ε + masking k := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  refine FiniteBlock.to_ideal k χ A ?_
  rw [score_eq,score_eq]
  obtain ⟨f,hf',ht⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _
    hf (feed k realView) (feed k idealView)
  exact ht.trans (compare k χ hl (IntervalDepth.enough k hd hu hb) _ hf')

end

end FormalProof4FHE.LWE.GSWOneCircular.PublicChallenge
