import FormalProof4FHE.LWE.GSWOneCircularGridUniformSecurity

/-! # Keeping a fresh LWE batch alongside a second experiment -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.JointCompression

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open AffineRelations (group proxy fee terms)
open FreshLabels (Kernel)
open FreshEntropy (reserve)
open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message penalty)
open UpperClass (phase fiber)
open ParityGrid (Layout encode)
open GridPrecision (Words)
open RelationNoise (rotate)
open BinaryAux (compressedView)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding

/-! ## A joint comparison with one list of binary overlap counts -/

section

open BoundedMoment
section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "obs" => HelperEntropy.Observation k
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)
variable {S : Type} [Fintype S]

theorem project (d : ℕ) (X : Ks → obs) (hx : X ∈ support (BinaryAux.draw k d)) :
    ∃ (C : mat d) (f : im d → obs), ∀ s, X s = f (BinaryAux.code C s) := by
  simp only [BinaryAux.draw,support_bind,Set.mem_iUnion,support_pure,Set.mem_singleton_iff] at hx
  obtain ⟨L,_,f,_,E,_,C,_,H,_,e,_,rfl⟩ := hx
  refine ⟨C,fun a ↦ NativeResize.widen (modulus k) L
    (NativeSpread.matrix C E H,(fun j ↦ ((a j).val : ZMod (modulus (atRoot k)))) ᵥ* H + e) f,?_⟩
  intro s
  simp only [BinaryAux.project_code]

theorem rewrite (d : ℕ) (D : offer) (s : Ks) (z : obs) :
    score (compressedView k d s z) D =
      expectation (BinaryAux.draw k d) (fun X ↦ test k D (X s + z)) := by
  simp only [compressedView,score,test,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    PartialSearch.event,expectation_pure]

noncomputable def gap (μ : S → ℝ) (x : S → Ks) (z : S → obs) (D E : S → offer) :=
  ∑ s, μ s * |score (translated k (x s) (z s)) (D s) - score (translated k (x s) (z s)) (E s)|

noncomputable def selected (μ : S → ℝ) (x : S → Ks) (z : S → obs) (D E : S → offer)
    {d : ℕ} (C : mat d) (V : im d → obs) :=
  ∑ s, μ s * |test k (D s) (V (BinaryAux.code C (x s)) + z s) -
    test k (E s) (V (BinaryAux.code C (x s)) + z s)|

def Close (d g : ℕ) (ε : ℝ) :=
  ∀ D : offer, Mixture wire D g → SourceRank.Close k d D ε

theorem compress {d g : ℕ} {ε δ : ℝ} (h : Close k d g ε)
    (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s)
    (x : S → Ks) (z : S → obs) (D E : S → offer)
    (hD : ∀ s, Mixture wire (D s) g) (hE : ∀ s, Mixture wire (E s) g)
    (ht : ∀ (C : mat d) (V : im d → obs), selected k μ x z D E C V ≤ δ) :
    gap k μ x z D E ≤ (∑ s, μ s) * (ε+ε) + δ := by
  unfold gap
  refine ClassRank.replace_sum μ hμ _ _
    (fun s ↦ score (compressedView k d (x s) (z s)) (D s))
    (fun s ↦ score (compressedView k d (x s) (z s)) (E s))
    (fun s ↦ h _ (hD s) _ _) (fun s ↦ h _ (hE s) _ _) ?_
  simp_rw [rewrite,← SquaredBias.expectation_sub]
  refine FreshEntropy.convex μ hμ (BinaryAux.draw k d)
    (fun X s ↦ test k (D s) (X (x s) + z s) - test k (E s) (X (x s) + z s)) ?_
  intro X hX
  obtain ⟨C,f,he⟩ := project k d X hX
  simp only [he]
  exact ht C f

end

end

/-! ## Retaining a full fresh batch in a second comparison -/

section

open Tangent.Clique.Direct.Reorder.Block.Fixed (expand total)

theorem mixture {X I : Type} [Fintype I] (R : ProbComp I) {D : I → X → ProbComp Bool}
    {W : Signals X} {g : ℕ} (h : ∀ i, Mixture W (D i) g) :
    Mixture W (fun x ↦ R >>= fun i ↦ D i x) g := by
  choose J inst p f hp hs hf he using h
  let _ : ∀ i, Fintype (J i) := inst
  refine ⟨Σ i, J i,inferInstance,fun z ↦ Pr[= z.1 | R].toReal * p z.1 z.2,
    fun z ↦ f z.1 z.2,fun z ↦ mul_nonneg ENNReal.toReal_nonneg (hp _ _),
    ?_,fun z ↦ hf _ _,fun x ↦ ?_⟩
  · simp only [Fintype.sum_sigma,← Finset.mul_sum,hs,mul_one,total]
  refine (Tangent.Clique.Direct.Reorder.Block.Fixed.expand R (fun i ↦ D i x)).trans ?_
  simp only [Fintype.sum_sigma,mul_assoc,← Finset.mul_sum,he]

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)
variable {S : Type} [Fintype S]

variable {I : Type} [Fintype I]

def view (R : ProbComp I) (D : I → offer) : offer := fun v ↦ R >>= fun i ↦ D i v

noncomputable def joint (μ : S → ℝ) (x : S → Ks) (z : obs)
    (A B : S → ProbComp I) (D : I → offer) :=
  gap k μ x (fun _ ↦ z) (fun s ↦ view k (A s) D) (fun s ↦ view k (B s) D)

def privateAt (d : ℕ) (μ : S → ℝ) (x : S → Ks)
    (A B : S → ProbComp I) (D : I → offer) (δ : ℝ) :=
  ∀ (C : mat d) (v : im d → View),
    (∑ s, μ s * |score (A s) (fun i ↦ D i (v (BinaryAux.code C (x s)))) -
      score (B s) (fun i ↦ D i (v (BinaryAux.code C (x s))))|) ≤ δ

theorem replace {d g : ℕ} {ε δ : ℝ} (h : Close k d g ε)
    (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s) (hm : (∑ s, μ s) = 1)
    (x : S → Ks) (z : obs) (A B : S → ProbComp I) (D : I → offer)
    (hD : ∀ i, Mixture wire (D i) g) (ht : privateAt k d μ x A B D δ) :
    joint k μ x z A B D ≤ (ε+ε) + δ := by
  refine le_trans (compress k h μ hμ x (fun _ ↦ z) (fun s ↦ view k (A s) D)
    (fun s ↦ view k (B s) D) (fun s ↦ mixture (A s) hD) (fun s ↦ mixture (B s) hD)
    (δ := δ) ?_) (by rw [hm,one_mul])
  intro C V
  exact ht C (fun u ↦ save (V u + z))

end

end

/-! ## One negligible loss uniformly over side experiments -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "obs" => HelperEntropy.Observation k
variable {S : Type} [Fintype S]

def Side (d g : ℕ) (ε : ℝ) :=
  ∀ (S I : Type) [Fintype S] [Fintype I] (μ : S → ℝ) (x : S → Ks)
    (z : obs) (A B : S → ProbComp I) (D : I → offer) (δ : ℝ),
    (∀ s, 0 ≤ μ s) → (∑ s, μ s) = 1 →
    (∀ i, Mixture wire (D i) g) → privateAt k d μ x A B D δ →
    joint k μ x z A B D ≤ ε + δ

theorem uniform {d g : ℕ} {ε : ℝ} (h : Close k d g ε) : Side k d g (ε+ε) :=
  fun _ _ _ _ μ x z A B D _ hμ hm hD ht ↦ replace k h μ hμ hm x z A B D hD ht

end

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Side i (dims (atRoot i)) (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := BinaryAux.transfer dims hd hl P
  refine ⟨_,negligible_ofReal_add he he,?_⟩
  filter_upwards [h] with i hi
  exact uniform i hi

end FormalProof4FHE.LWE.GSWOneCircular.JointCompression
