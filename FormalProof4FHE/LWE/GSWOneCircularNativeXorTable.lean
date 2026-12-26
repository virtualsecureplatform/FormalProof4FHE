import FormalProof4FHE.LWE.GSWOneCircularNativeXorForms

/-! # Security with retained responses and all fresh GSW masks -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeXor
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

/-! ## Affine offsets selected by parity labels -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeHints (observeBody reserve)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "R" => ZMod (modulus k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
local notation "Q" => StoredParity.signal (native k) pub

abbrev Layout (n b d : ℕ) := (Fin b × Option (Fin d) × Option (Fin d)) ↪ Fin n

variable {b d : ℕ} (ι : Layout (dimension k) b d)

def Keep (c : Fin M) := Retain ι (gshape c) (gwt c)

noncomputable def table (s : Ks) : Body := fun c ↦
  if Keep k ι c then Q s c else 0

theorem coefficients (l : Label ι) (c : Fin M) :
    ∃ (a : Fin N → R) (t : R), ∀ s : Ks, record ι s = l →
      table k ι s c = binaryEmbed s ⬝ᵥ a + t := by
  by_cases h : Keep k ι c
  · apply Fits.congr (P := same ι l) (fits_term ι l (gshape c) (gwt c) h)
    intro s _
    unfold table
    rw [ite_eq_left h]
    rfl
  · apply Fits.congr (P := same ι l) (constant (0:R))
    intro s _
    simp [table,h]

theorem affine :
    ∃ (A : Label ι → Mask) (t : Label ι → Body), ∀ s : Ks,
      table k ι s = binaryEmbed s ᵥ* A (record ι s) + t (record ι s) := by
  choose a t ha using coefficients k ι
  refine ⟨fun l ↦ Matrix.of (fun i c ↦ a l c i),t,?_⟩
  intro s
  ext c
  exact ha (record ι s) c s rfl

theorem label_budget (h : reserve k ≤ b*d) : 2 * Fintype.card (Label ι) ≤ NativeHints.budget k := by
  apply NativeHints.labels_fit k (roots ι)
  rwa [roots_card]

noncomputable def comparison (f : Label ι → ViewObserver k) :=
  𝔼 s, |observeBody k (f (record ι s)) s (table k ι s) -
    observe k (f (record ι s)) s (blank k)|

theorem bounded (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ {b d : ℕ} (ι : Layout (dimension i) b d), reserve i ≤ b*d →
      ∀ f : Label ι → ViewObserver i, (∀ l, Mixture (wires i) (f l) (P.eval i)) →
        comparison i ι f ≤ ε i := by
  obtain ⟨ε,he,h⟩ := NativeHints.affine_messages hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro b d ι ht f hf
  obtain ⟨A,t,ha⟩ := affine i ι
  simpa only [comparison,ha] using hi _ (label_budget i ι ht) (record ι) A t f hf

end

/-! ## Stored-key security on all retained responses and unrestricted masks -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeHints (observeBody reserve)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k

variable {b d : ℕ} (ι : Layout (dimension k) b d)

def Reads (f : ViewObserver k) : Prop :=
  ∀ (A : Mask) (u v : Body), (∀ c, Keep k ι c → u c = v c) →
    f (save (A,u)) = f (save (A,v))

theorem restrict_signal (f : ViewObserver k) (hf : Reads k ι f) (s : Ks) :
    observe k f s s = observeBody k f s (table k ι s) := by
  rw [NativeHints.genuine_body,NativeHints.body_formula,NativeHints.body_formula]
  apply Finset.expect_congr rfl
  intro A _
  unfold NativeHints.trial
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  refine evalDist_bind_congr' _ fun e ↦ ?_
  apply congrArg evalDist
  apply hf
  intro c hc
  simp only [Pi.add_apply,table,ite_eq_left hc]

theorem gap_le (f : ViewObserver k) (hf : Reads k ι f) :
    advantage (native k) N pub (fresh k) f ≤ comparison k ι (fun _ ↦ f) := by
  rw [NativeHints.advantage_eq]
  simp_rw [restrict_signal k ι f hf]
  exact Finset.abs_expect_le _ _

theorem secure (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P)
    (h : ∀ᶠ i in atTop, ∃ (b d : ℕ) (ι : Layout (dimension i) b d),
      reserve i ≤ b*d ∧ Reads i ι (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,he,hε⟩ := bounded hl P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hε] with i hi hi'
  obtain ⟨b,d,ι,ht,hr⟩ := hi
  exact ENNReal.ofReal_le_ofReal ((gap_le i ι (f i) hr).trans
    (hi' ι ht (fun _ ↦ f i) (fun _ ↦ hf i)))

end

/-! ## The precise retained columns in a fresh GSW key -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeHints (observeBody reserve)
variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "R" => ZMod (modulus k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)

variable {b d : ℕ} (ι : Layout (dimension k) b d)

open GSWBinaryRandomization (selfKeyShape selfKeyWeight)
open GSWMixedRandomization (jointShape jointWeight)

theorem keep_public (i : Fin pub) : Keep k ι (row i) := by
  simp [Keep,Retain,shape,jointShape,publicColumn]

theorem keep_linear (i : Fin N) (ℓ : Fin Wg) :
    Keep k ι (levelRow k (i,0) ℓ) := by
  simp [Keep,Retain,shape,jointShape,selfKeyShape,levelRow,
    selfKeyPosition_selfKeyColumn]

theorem keep_pair (i j : Fin N) (ℓ : Fin Wg) :
    Keep k ι (levelRow k (i,j.succ) ℓ) ↔ Allowed ι i j (-((2:R)^ℓ.val)) := by
  simp [Keep,Retain,shape,jointShape,selfKeyShape,GSWMixedStoredView.weight,jointWeight,
    selfKeyWeight,levelRow,selfKeyPosition_selfKeyColumn]
  rfl

theorem keep_diagonal (i : Fin N) (ℓ : Fin Wg) :
    Keep k ι (levelRow k (i,i.succ) ℓ) :=
  (keep_pair k ι i i ℓ).mpr (.inl rfl)

theorem keep_exterior (i j : Fin N) (ℓ : Fin Wg)
    (h : i ∉ Set.range ι ∨ j ∉ Set.range ι) : Keep k ι (levelRow k (i,j.succ) ℓ) := by
  rw [keep_pair]
  exact .inr (h.imp_right Or.inl)

def top : Fin Wg :=
  ⟨width k - 1,by
    change width k - 1 < width k
    unfold width scale
    exact Nat.sub_lt (by positivity) (by decide)⟩

theorem half_weight (hk : 1 ≤ k) : Half (-((2:R)^(top k).val)) := by
  have hw : 2 ≤ width k := by unfold width scale; nlinarith
  change Half (-((2:R)^(width k-1)))
  constructor
  · refine ⟨-((2:R)^(width k-2)),?_⟩
    rw [mul_neg,← pow_succ',show width k-2+1 = width k-1 by omega]
  rw [← neg_add,← two_mul,← pow_succ',show width k-1+1 = width k by omega]
  have e : (2:R)^(width k) = ↑(modulus k) := by
    rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow]
    exact congrArg (Nat.cast : ℕ → R) (show 2^(width k) = modulus k by unfold modulus; rfl)
  rw [e,ZMod.natCast_self,neg_zero]

theorem keep_top (hk : 1 ≤ k) (i j : Fin N) (h : Together ι i j) :
    Keep k ι (levelRow k (i,j.succ) (top k)) := by
  rw [keep_pair]
  exact .inr (.inr (.inr (.inr ⟨h,half_weight k hk⟩)))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeXor
