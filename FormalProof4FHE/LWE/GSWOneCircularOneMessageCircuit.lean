import FormalProof4FHE.LWE.GSWOneCircularSharedReadsSecurity

/-! # One evaluation in the two-stage IND-CPA challenge -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OneMessage
open OracleComp
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWAccumulator GSWMasking
open GSWQuadraticPreimageGSW (StoredAdversary)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries uses)
open Finset
open PublicChallenge (levels candidates post)
open TwoStage (delivered outputs success)
open Switch.Slice.Partial.Graph.Gates (inputs_used)

section

variable (k : ℕ)
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
variable (χ : ProbComp (ZMod (modulus k)))
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))

/-! ## A single invocation for both message choices -/

/-- The sampled bit m is used as the message itself. If the messages
agree, there is no information about the choice and m supplies an
independent fair result. Otherwise m identifies the hidden choice. -/
def accept (m p a guess : Bool) : Bool :=
  if p == a then m else (m == p) == guess

theorem coin (p a : Bool) (guess : Bool → Bool) :
    evalDist (do
      let bit ← $ᵗ Bool
      pure (bit == guess (if bit then p else a))) =
    evalDist (do
      let m ← $ᵗ Bool
      pure (accept m p a (guess m))) := by
  apply evalDist_ext
  intro z
  rw [probOutput_bind_uniformBool,probOutput_bind_uniformBool]
  cases p <;> cases a <;> cases h : guess true <;> cases e : guess false <;>
    simp [accept,h,e,add_comm]

variable {σ : Type} (first : StoredParity.Circuit.View k → Bool × Bool × σ)
  (last : σ → StoredCiphertext (native k) (dimension k+1) → Bool)

def result (m : Bool) (Y : Input) : Bool :=
  let y := first Y.1
  accept m y.1 y.2.1 (last y.2.2 (Y.2 m))

theorem gate {b : ℕ} (hb : Builds (TwoStage.source k) (outputs k first last) b) (m : Bool) :
    Builds (PublicChallenge.inputs k) {result k first last m} (b+3) := by
  let U := pull (delivered k m) (outputs k first last)
  have hu : Builds (PublicChallenge.inputs k) U b := by
    simpa only [zero_add] using (TwoStage.route k m).series (hb.subst (delivered k m))
  let firstBit (Y : Input) := (first Y.1).1
  let secondBit (Y : Input) := (first Y.1).2.1
  let guess (Y : Input) := last (first Y.1).2.2 (Y.2 m)
  have hp : firstBit ∈ U := ⟨_,Or.inl rfl,rfl⟩
  have ha : secondBit ∈ U := ⟨_,Or.inr (Or.inl rfl),rfl⟩
  have hg : guess ∈ U := ⟨_,Or.inr (Or.inr rfl),rfl⟩
  exact hu.series (combine (.gate hp ha (· == ·)) (.gate hp hg (fun p t ↦ (m == p) == t))
    (fun same yes ↦ if same then m else yes))

/-! ## Averaging the original independent adversary tapes -/

/-- The swap of challenge and message uses randomness independent
of both stages. No extra copy of the adversary is needed. -/
theorem fits {A : Attack} {b : ℕ} (h : TwoStage.Bounded k A b) :
    PublicChallenge.Fits k A (b+3) := by
  obtain ⟨I,J,hI,hJ,p,r,first,last,hp,hr,hb⟩ := h
  let coins : ProbComp (I × J × Bool) := do
    let i ← p
    let j ← r
    let m ← $ᵗ Bool
    return (i,j,m)
  let out (z : I × J × Bool) := result k (first z.1) (last z.2.1) z.2.2
  have he (Y : Input) : evalDist (post k A Y) =
      evalDist (coins >>= fun z ↦ pure (out z Y)) := by
    simp only [post,coins,bind_assoc,LawfulMonad.pure_bind]
    conv_lhs => rw [evalDist_bind_bind_swap]
    refine (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (hp Y.1) _).trans ?_
    simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
    refine evalDist_bind_congr' _ fun i ↦ ?_
    refine Eq.trans (b := evalDist (do
      let bit ← $ᵗ Bool
      let j ← r
      pure (success k (first i) (last j) bit Y))) ?_ ?_
    · refine evalDist_bind_congr' _ fun bit ↦ ?_
      refine (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (hr _ _) _).trans ?_
      simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,success]
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun j ↦ ?_
    exact coin (first i Y.1).1 (first i Y.1).2.1 (fun m ↦ last j (first i Y.1).2.2 (Y.2 m))
  obtain ⟨Z,hZ,w,f,hw,hs,hf,ha⟩ := of_coins coins out
    (fun z ↦ gate k _ _ (hb z.1 z.2.1) z.2.2)
  refine ⟨Z,hZ,w,f,hw,hs,hf,fun Y ↦ ?_⟩
  exact (congrArg ENNReal.toReal (probOutput_congr (rfl : true = true) (he Y))).trans (ha Y)

/-! ## Control positions independent of encryption randomness -/

theorem input (a : Input → Bool) (ha : a ∈ PublicChallenge.inputs k) :
    ∃ V : Entries N, V.card ≤ 1 ∧ ∀ t : Tape, uses g pub (a ∘ candidates k t) V := by
  rcases ha with ⟨f,hf,rfl⟩ | ⟨⟨bit,i,j⟩,h,rfl⟩
  · obtain ⟨V,hv,he⟩ := Switch.Slice.Partial.Graph.Gates.Unread.input g pub hf
    exact ⟨V,hv,fun _ ↦ he⟩
  refine ⟨∅,by simp,?_⟩
  intro t X Y hXY
  have he := PublicChallenge.public_eq k _ X Y hXY
  simp only [Function.comp_apply,PublicChallenge.entry,candidates,he]

/-- The same control entries suffice for every public selector tape. -/
theorem reads {b d : ℕ} (h : NativeSize.Limit k d b)
    {f : Input → Bool} (hf : Builds (PublicChallenge.inputs k) {f} b) :
    ∃ A V, d ≤ Finset.card A ∧ NativeInterior.Avoids k A V ∧
      ∀ t : Tape, uses g pub (f ∘ candidates k t) V := by
  obtain ⟨V,hv,lv,dv⟩ := inputs_used hf {f} (by simp)
  choose! B hb hr using fun v (h : v ∈ V) ↦ input k v (hv h)
  have hs : (V.biUnion B).card ≤ b+1 := by
    refine (card_biUnion_le (s := V) (t := B)).trans ((sum_le_sum hb).trans ?_)
    simpa [add_comm] using lv
  obtain ⟨A,ha,he⟩ := NativeSize.block k h _ hs
  refine ⟨A,V.biUnion B,ha,he,?_⟩
  intro t X Y hXY
  refine dv _ _ (fun v hV ↦ hr v hV t X Y ⟨hXY.1,?_⟩) f (by simp)
  exact fun i j hi ↦ hXY.2 i j fun u z hz ↦ mem_biUnion.mpr ⟨v,hV,hi u z hz⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.OneMessage
