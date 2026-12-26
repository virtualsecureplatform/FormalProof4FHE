import FormalProof4FHE.LWE.GSWOneCircularNativeLogGapSecurity

/-! # Conditional tests chosen separately at each response vector -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSketch
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (response observeBody body upperPart)
open NativeFixedBody (test fixed uniform)
open GSWQuadraticPreimageGSW

/-! ## Changing the body coordinate in the conditional experiment -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)

noncomputable def centered (f : ViewObserver k) (x : Body) (A : Mask) :=
  response k f A x - uniform k f x

noncomputable def residual (p : Fin N) (f : ViewObserver k) (s : Ks) (v b x : Body) :=
  fixed k p f s v b x - uniform k f x

theorem residual_eq (p : Fin N) (f : ViewObserver k) (s : Ks) (v b x : Body) :
    residual k p f s v b x = expectation Noise (fun e ↦
      𝔼 A, centered k f x (A + NativeFixedBody.patch k p (b-(binaryEmbed s ᵥ* A + v + e)))) := by
  simp only [residual,NativeFixedBody.fixed_eq,centered,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,SquaredBias.expectation_sub,expectation_const]

theorem congr_residual (p : Fin N) (f : ViewObserver k) (s : Ks) (v b x y : Body)
    (h : centered k f x = centered k f y) :
    residual k p f s v b x = residual k p f s v b y := by
  simp only [residual_eq,h]

theorem reparametrize (p : Fin N) (f : ViewObserver k) (s : Ks) (v b x : Body) :
    residual k p f s (v+b-x) b x = residual k p f s v x x := by
  rw [residual_eq,residual_eq]
  apply congrArg (expectation Noise)
  funext e
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [show b-(binaryEmbed s ᵥ* A + (v+b-x) + e) = x-(binaryEmbed s ᵥ* A + v + e) by abel]

noncomputable def deviation (f : ViewObserver k) (s : Ks) (v : Body) :=
  observeBody k f s v - 𝔼 b, uniform k f b

theorem conditional (p : Fin N) (f : ViewObserver k) (s : Ks) (hp : s p = true)
    (v : Body) (B : Equiv.Perm Body) :
    deviation k f s v = 𝔼 b, residual k p f s (v+b-B b) b (B b) := by
  simp only [deviation,reparametrize]
  rw [Fintype.expect_equiv B _ (fun x ↦ residual k p f s v x x) (fun _ ↦ rfl)]
  simp only [residual,Finset.expect_sub_distrib]
  have h := NativeFixedBody.conditioned k p s hp v 0 f
  simp only [add_zero] at h
  rw [h]

end

/-! ## Choosing the affine phase and response test at each fixed body -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))
local notation "Flow" => Bits (dimension k) → Equiv.Perm (Correction.Affine.Body k)
local notation "Phase" => Bits (dimension k) → Correction.Affine.Body k

def Local (f : ViewObserver k) (C : Phase) (B : Flow) (b : Body) :=
  ∃ (L : Type) (_ : Fintype L), 2 * Fintype.card L ≤ NativeHints.budget k ∧
    ∃ (a : Ks → L) (A : L → Mask) (v x : L → Body),
      ∀ s, C s + b - B s b = binaryEmbed s ᵥ* A (a s) + v (a s) ∧
        centered k f (B s b) = centered k f (x (a s))

noncomputable def charge (p : Fin N) (f : ViewObserver k) (C : Phase) (B : Flow)
    (b : Body) (s : Ks) :=
  |residual k p f s (C s + b - B s b) b (B s b)|

theorem per_body (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Fin (dimension i)) (f : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
        ∀ C B b, Local i f C B b → (𝔼 s, charge i p f C B b s) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := NativeHints.stored_bound hl (NativeFixedBody.budget P)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi
  intro p f hf C B b he
  obtain ⟨L,_,hl,a,A,v,x,ha⟩ := he
  have hb := hi L hl a (fun l ↦ (-A l,v l)) (fun l ↦ test i p b (x l) f)
    (fun _ ↦ NativeFixedBody.gates i P f hf _ _ _)
  refine le_trans ?_ hb
  refine Finset.expect_le_expect fun s _ ↦ ?_
  unfold charge
  rw [(ha s).1,congr_residual i p f s _ _ _ _ (ha s).2]
  unfold residual fixed
  rw [NativeHints.translate_body,NativeFixedBody.ideal_eq]

noncomputable def total (f : ViewObserver k) (C : Phase) :=
  𝔼 s : Ks, if ∃ p, s p = true then |deviation k f s (C s)| else 0

theorem collect (f : ViewObserver k) (C : Phase) (B : Flow) :
    total k f C ≤ ∑ p, 𝔼 b, 𝔼 s, charge k p f C B b s := by
  have he (p : Fin N) : (𝔼 b, 𝔼 s, charge k p f C B b s) =
      𝔼 s, 𝔼 b, charge k p f C B b s := Finset.expect_comm _ _ _
  simp_rw [he]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have h (p : Fin N) (_ : p ∈ Finset.univ) : 0 ≤ 𝔼 b, charge k p f C B b s :=
    Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  split
  · rename_i hs
    obtain ⟨p,hp⟩ := hs
    rw [conditional k p f s hp _ (B s)]
    exact (Finset.abs_expect_le _ _).trans (Finset.single_le_sum h (Finset.mem_univ p))
  exact Finset.sum_nonneg h

def Covered (f : ViewObserver k) (C : Phase) :=
  ∃ B : Flow, ∀ b, Local k f C B b

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem mean_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (f : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
        ∀ C, Covered i f C → total i f C ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := per_body hl P
  have he : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*ε i)) := by
    simpa only [size_eq] using scaled size hε
  refine ⟨_,he,?_⟩
  filter_upwards [h] with i hi
  intro f hf C hc
  obtain ⟨B,hB⟩ := hc
  refine (collect i f C B).trans ?_
  have hx (p : Fin (dimension i)) (_ : p ∈ Finset.univ) :
      (𝔼 b, 𝔼 s, charge i p f C B b s) ≤ ε i := by
    refine (Finset.expect_le_expect (s := Finset.univ) (fun b _ ↦ hi p f hf C B b (hB b))).trans ?_
    rw [Finset.expect_const Finset.univ_nonempty]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum hx

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSketch
