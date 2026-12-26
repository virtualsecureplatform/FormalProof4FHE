import FormalProof4FHE.LWE.GSWOneCircularProjectionSizeScore

/-! # Communication between the key and orientation inputs under binary LWE -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionSize
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open NativeBias (takeRows lifted coins dither pay uniform_average iid_average mean_uniform mean_law
  correlated independentMean)
open TFHE.NoiseBounds

/-! ## A local protocol on the projection rows suffices -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))

local notation "idx" => atRoot k

local notation "Half" => (1/2:ℝ)^k

open NativeMoment (Covers of_exponent integrate_sign)
open NativeBias (sampleAt deviation deviation_bound)
open NativeCube (Balanced deviation_balanced)

def length (d : ℕ → ℕ) (i : ℕ) := width (atRoot i) * d (atRoot i)

theorem card : Fintype.card (im) = 2^(length d k) := by
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,length,pow_mul]
  rw [show modulus idx = 2^width idx by unfold modulus; rfl]

theorem covers (r : ℕ) : Covers r (im) := by
  apply of_exponent (width idx)
  intro x
  funext i
  rw [Pi.smul_apply,Pi.zero_apply,← show modulus idx = 2^width idx by unfold modulus; rfl]
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

variable {G : Type} [AddCommGroup G] [Fintype G] {n r : ℕ}

theorem compare (D₀ : G → G) (hD : NativeCube.Representative r D₀)
    (F : (Fin n → G) → G → Bits n → ℝ)
    (hp : ∀ z, NativeRows.Pass r k (fun T s ↦ F T z s)) :
    (𝔼 s, |correlated D₀ F s - independentMean F s|) ≤ Half := by
  obtain ⟨W,hw,he⟩ := integrate_sign D₀ F
  rw [he,Finset.expect_comm,Finset.mul_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro z _
  let f := fun s y ↦ deviation D₀ (z+y) * W s
  have hf (s y) : |f s y| ≤ 1 := by
    unfold f
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw s)).trans (deviation_bound _ _)
  have hb (s) : Balanced r (f s) := by
    intro y
    simp only [f,← add_assoc,← Finset.expect_mul,
      deviation_balanced _ hD _,zero_mul]
  simpa only [f,sampleAt,sub_eq_add_neg] using hp z f hf hb

end

/-! ## Two-way protocols with an arbitrary choice of orientations -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "D" => d (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)

local notation "Family" => Bits (dimension k) → ViewObserver k

local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k

open NativeWindow (Shared Clean Wide prepare sample)
open NativeLevel (Fit)
open NativeSparse (Random)
local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "channel" => Bits (dimension k) → Bits (dimension k)

def Protocol (a h : ℕ) (F : Family) :=
  ∀ X : Obs, Clean k X → ∃ (b : ℕ) (f : Obs → Ks → ℝ),
    b+N+2^h*(2*length d k+k) ≤ a*N ∧ Random a b f ∧
    ∀ Y s, Clean k Y → Shared k allBits Y X → Pr[= true | F s (save Y)].toReal = f Y s

theorem shared (hk : scaleOK) (c : Low) (x : Seeds) (T T' : Tmat) (e : Fin M → Q) (z : im) :
    Shared k allBits (simulate k d hk c x T e z) (simulate k d hk c x T' e z) := by
  refine ⟨?_,rfl⟩
  ext i j
  simp only [NativeRows.publicMask,Matrix.of_apply,Finset.mem_univ,ite_true,
    simulate,lifted,HelperEntropy.join]
  rw [NativeRows.low_row k hk,NativeRows.low_row k hk]

theorem accurate (hk : scaleOK) (hw : Wide k) {a h : ℕ} {δ : ℝ}
    (hr : 0 < h) (ht : Fit (2^h) a δ) (F : Family) (hf : Protocol k d a h F)
    (b : Ks) (u : channel) :
    Accurate k d hk h (sample k b u F) Half := by
  intro c x e
  apply compare k _ (representative k d h)
  intro z
  let Y (T : Tmat) := prepare k b (simulate k d hk c x T e z)
  have hc (T : Tmat) : Clean k (Y T) := NativeOrientation.select_normal k _
  obtain ⟨B,f,hB,htree,he⟩ := hf (Y 0) (hc _)
  have hu (T : Tmat) : Shared k allBits (Y T) (Y 0) :=
    NativeWindow.prepare_shared k hw _ _ _ (shared k d hk c x T 0 e z) b
  have hp := NativeSparse.random_pass hr ht (covers k d h) (card k d) hB
    (htree.pull Y (fun s ↦ Parity.combine (u s) b))
  convert hp using 1
  funext T s
  simp only [payoff,pay,sample,NativeWindow.post_score]
  exact he _ _ (hc T) (hu T)

end

/-! ## The fresh-key communication comparison under binary LWE at a chosen dimension -/

section

variable (k : ℕ) (d : ℕ → ℕ)

local notation "Family" => Bits (dimension k) → ViewObserver k

open NativeDisclosure (Families Safe Bounded Paid safe_of_paid restored)
open NativeWindow (wide sample sample_size)
open NativeLevel (Fit)

/-- All communication budgets apply to the normalized key at each fixed
value of the shared data. The observer itself has polynomial gate cost. -/
def Feasible (F : Family) :=
  ∃ (a h : ℕ) (δ : ℝ), 0 < h ∧ Fit (2^h) a δ ∧ Enough k h ∧ Protocol k d a h F

theorem universal (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (F : Families) (hf : Bounded P F)
    (h : ∀ᶠ i in atTop, Feasible i d (F i)) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ u, Paid i u (F i) (ε i) := by
  obtain ⟨ε,he,ht⟩ := bounded d hd hl (NativeOrientation.charge + P)
  refine ⟨ε,he,?_⟩
  filter_upwards [h,wide,ht] with i hi hw hb
  obtain ⟨a,r,δ,hr,hfit,hen,hp⟩ := hi
  intro u b
  have hg := hb r hen (sample i b u (F i)) (sample_size i b u (F i) P (hf i))
    (fun hk ↦ accurate i d hk hw hr hfit _ hp b u)
    (fun hk s ↦ accurate i d hk hw hr hfit _ hp b (fun _ ↦ u s))
  simp only [NativeProtocol.gap,NativeProtocol.difference,NativeWindow.observe_zero] at hg
  exact hg

theorem family (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (F : Families) (hf : Bounded P F)
    (h : ∀ᶠ i in atTop, Feasible i d (F i)) : Safe F := by
  obtain ⟨ε,he,ht⟩ := universal d hd hl P F hf h
  apply safe_of_paid _ he
  filter_upwards [ht] with i hi
  exact ⟨hi _,hi _⟩

theorem original (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (F : ∀ i, ViewObserver i) (hf : Small F P)
    (h : ∀ᶠ i in atTop, Feasible i d (restored i (F i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (F i))) := by
  have he := family d hd hl (NativeFlip.cost P) (fun i ↦ restored i (F i))
    (fun i ↦ NativeDisclosure.restored_size i P (F i) (hf i)) h
  simpa only [Safe,NativeDisclosure.restored_eq] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionSize
