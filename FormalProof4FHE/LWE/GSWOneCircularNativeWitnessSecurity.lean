import FormalProof4FHE.LWE.GSWOneCircularNativeWitnessRates

/-! # Security with shared controls and short certificates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeWitness
open Prediction BooleanRestriction

section

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open StoredParity.Circuit StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open GSWStoredSecurityView
open NativeSlice (Uniform)
open NativeShift (Correct build_observer layers_eval available available_subset
  preserves entry_eq)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "ZType" => Bits (dimension k) → HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "O" => StoredParity.Circuit.View k

/-- The pattern can be sampled by picking an outer label and then a uniform
string of n free bits. The label determines an injection into full patterns.
After fixing this label and the batch, each feature must have short
one-sided certificates on the free bits. -/
def Covered (d p w : ℕ) (T : Signals O) :=
  ∃ (n : ℕ) (I : Type) (_ : Fintype I) (_ : Nonempty I)
      (ρ : I → Bits n → Ks) (Z : ZType),
    needed d p k w ≤ n ∧ Uniform ρ ∧ (∀ j, Function.Injective (ρ j)) ∧
    Correct k Z ∧ ∀ f ∈ T, ∀ (X : Obs) j, Witness w (fun s ↦ f (save (X + Z (ρ j s))))

theorem feature_original (hl : Hard dimension) (D : ∀ i, ViewObserver i)
    (d p : ℕ) (P Q : Polynomial ℕ) (w : ℕ → ℕ)
    (T : ∀ i, Signals (StoredParity.Circuit.View i))
    (hg : ∀ i, ∀ f ∈ T i, Builds (StoredParity.Circuit.wires i) {f} (Q.eval i))
    (h : ∀ i, BooleanRestriction.Observer (T i) (P.eval i) d (D i))
    (hw : ∀ᶠ i in atTop, 0 < w i ∧ Covered i d p (w i) (T i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  have hs : Small D (NativeShift.layers P Q d) := by
    intro i
    rw [layers_eval]
    exact build_observer (h i) (hg i)
  apply NativeShift.pieces_secure hl _ D hs _ (total_negligible d p P)
  filter_upwards [hw,rank_bound d p] with i hi hb
  obtain ⟨hpos,n,I,hI,hne,ρ,Z,hr,hu,hj,hz,hf⟩ := hi
  refine ⟨Z,hz,?_⟩
  have hn := (middle_le i d p (w i)).trans hr
  have hv := active_le i d p
  let σ := drawBoth (w := w i) (t := time d p i) (d := d) hn hv
  apply pieces i (σ := together ρ σ)
    (fun r ↦ (hj r.1).comp (injectiveBoth _ _ r.2))
    (uniform_together hu (uniformBoth _ _)) hb
  intro X
  exact simple_of_observer (h i) hn hv hr le_rfl hpos
    ((by decide : 0 < (2:ℕ)).trans_le (lower _ _ _)) ρ
    (fun s ↦ storeTranscript (native i) (n := dimension i) (p := publicSamples i)
      (X + Z s)) (fun _ ha ↦ hf _ ha X)

/-- The union of the input words available at individual controls.
All public words and all positions outside the gadget are shared. -/
def shared (C : Finset (Fin N)) : Signals O :=
  { f | ∃ i ∈ C, f ∈ available k i }

def blocks (w B : ℕ) : Signals O :=
  { f | ∃ C : Finset (Fin N), C.card ≤ w ∧ Builds (shared k C) {f} B }

theorem shared_subset (C : Finset (Fin N)) : shared k C ⊆ S := by
  rintro _ ⟨i,_,hi⟩
  exact available_subset k i hi

theorem build_block (w B : ℕ) : ∀ f ∈ blocks k w B, Builds S {f} B := by
  rintro f ⟨C,_,hf⟩
  exact NativeShift.widen hf (shared_subset k C)

theorem block_covered (w B d p : ℕ) (hn : needed d p k w ≤ N) :
    Covered k d p w (blocks k w B) := by
  refine ⟨N,Unit,inferInstance,inferInstance,fun _ ↦ id,stamp g pub,hn,
    fun F ↦ by simp,fun _ ↦ Function.injective_id,NativeShift.message_correct k,?_⟩
  rintro f ⟨C,hC,hf⟩ X _
  apply of_set C hC
  intro r s he
  apply preserves _ _ hf _ f (Set.mem_singleton _)
  rintro _ ⟨i,hi,j,hj,rfl⟩
  exact entry_eq k X i r s (he i hi) j hj

def Controls (w : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ (d : ℕ) (P Q : Polynomial ℕ), ∀ i,
    BooleanRestriction.Observer (blocks i (w i) (Q.eval i)) (P.eval i) d (D i)

theorem controls_original (hl : Hard dimension) (D : ∀ i, ViewObserver i)
    (p : ℕ) {w : ℕ → ℕ} (hw : ∀ᶠ i in atTop, Fits p i (w i)) (h : Controls w D) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨d,P,Q,hP⟩ := h
  apply feature_original hl D d p P Q w (fun i ↦ blocks i (w i) (Q.eval i))
    (fun i ↦ build_block i _ _) hP
  filter_upwards [hw,room d p] with i hi hr
  exact ⟨hi.1,block_covered i _ _ _ _ (hr _ hi)⟩

theorem linear_original (hl : Hard dimension) (D : ∀ i, ViewObserver i)
    (h : Controls (fun i ↦ i+1) D) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  controls_original hl D 2 (Eventually.of_forall fun i ↦ ⟨by omega,le_rfl⟩) h

open Parity (flipBy)
variable {r : ℕ}

noncomputable def fill (j : Fin r ↪ Fin N) (y : Ks) (x : Bits r) :=
  Parity.combine y (spread j x)

theorem fill_uniform (j : Fin r ↪ Fin N) : Uniform (fill k j) := by
  intro F
  have he (x : Bits r) : (𝔼 y, F (fill k j y x)) = 𝔼 y, F y := by
    apply Fintype.expect_equiv (flipBy (spread j x))
    intro y
    apply congrArg F
    funext i
    exact Bool.xor_comm _ _
  rw [Finset.expect_comm]
  simp only [he,Finset.expect_const Finset.univ_nonempty]

theorem fill_injective (j : Fin r ↪ Fin N) (y : Ks) : Function.Injective (fill k j y) := by
  intro x z h
  have he := (flipBy y).injective (show flipBy y (spread j x) = flipBy y (spread j z) from h)
  funext a
  exact (spread_at j a x).symm.trans ((congrFun he _).trans (spread_at j a z))

def reserve (j : Fin r ↪ Fin N) (C : Finset (Fin r)) : Signals O :=
  { f | ∃ i, (∀ a, j a = i → a ∈ C) ∧ f ∈ available k i }

def groups (j : Fin r ↪ Fin N) (w B : ℕ) : Signals O :=
  { f | ∃ C : Finset (Fin r), C.card ≤ w ∧ Builds (reserve k j C) {f} B }

theorem build_group (j : Fin r ↪ Fin N) (w B : ℕ) :
    ∀ f ∈ groups k j w B, Builds S {f} B := by
  rintro f ⟨C,_,hf⟩
  apply NativeShift.widen hf
  rintro _ ⟨i,_,hi⟩
  exact available_subset k i hi

theorem group_covered (j : Fin r ↪ Fin N) (w B d p : ℕ) (hn : needed d p k w ≤ r) :
    Covered k d p w (groups k j w B) := by
  refine ⟨r,Ks,inferInstance,inferInstance,fill k j,stamp g pub,hn,
    fill_uniform k j,fill_injective k j,NativeShift.message_correct k,?_⟩
  rintro f ⟨C,hC,hf⟩ X y
  apply of_set C hC
  intro a b he
  apply preserves _ _ hf _ f (Set.mem_singleton _)
  rintro _ ⟨i,hi,l,hl,rfl⟩
  apply entry_eq k X i _ _ _ l hl
  by_cases hx : ∃ z, j z = i
  · obtain ⟨z,rfl⟩ := hx
    simp [fill,Parity.combine,spread_at,he z (hi z rfl)]
  · simp [fill,Parity.combine,BooleanRestriction.spread,hx]

theorem group_original (hl : Hard dimension) (D : ∀ i, ViewObserver i) (d p : ℕ)
    (P Q : Polynomial ℕ) (w r : ℕ → ℕ) (j : ∀ i, Fin (r i) ↪ Fin (dimension i))
    (hr : ∀ᶠ i in atTop, 0 < w i ∧ needed d p i (w i) ≤ r i)
    (h : ∀ i, BooleanRestriction.Observer (groups i (j i) (w i) (Q.eval i)) (P.eval i) d (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply feature_original hl D d p P Q w (fun i ↦ groups i (j i) (w i) (Q.eval i))
    (fun i ↦ build_group i _ _ _) h
  filter_upwards [hr] with i hi
  exact ⟨hi.1,group_covered i _ _ _ _ _ hi.2⟩

theorem vanishing (d p : ℕ) (w : ℕ → ℕ) (hw : ∀ᶠ i in atTop, Fits p i (w i))
    (c : ℕ) : ∀ᶠ i in atTop, c * needed d p i (w i) ≤ dimension i := by
  filter_upwards [hw,room_multiple d p c] with i hi hc
  exact hc _ hi

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeWitness
