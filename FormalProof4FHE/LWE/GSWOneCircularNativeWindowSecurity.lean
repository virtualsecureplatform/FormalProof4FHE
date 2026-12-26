import FormalProof4FHE.LWE.GSWOneCircularNativeWindowShared

/-! # Interactive disclosure on the genuine normalized key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeWindow
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeRows (chosen chosen_card put outside insertRows insert_outside publicMask)
open NativeBlock (Apart)
open NativeMoment (integrate_sign image_covers)
open NativeSparse (Random)
open NativeLevel (Fit)
open NativeCube (Enough)
open LeftoverHash (binarySubsetSum)

/-! ## Adaptive two-way communication with shared responses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Cells" => Finset (Fin (dimension k))

local notation "channel" => Bits (dimension k) → Bits (dimension k)

local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "im" => HelperEntropy.Image k
local notation "Tmat" => Fin (dimension k) → HelperEntropy.Image k
local notation "MapX" => (Fin (dimension k) → HelperEntropy.Image k) → HelperEntropy.Image k →
  HelperEntropy.Observation k
local notation "Shape" u:arg => (Fin u ⊕ Fin (dimension k - u)) ≃ Fin (dimension k)
local notation "Selector" => HelperEntropy.Observation k → Bits (dimension k) → Finset (Fin (dimension k))
local notation "bits" => NativeAux.bits k
open NativeOrientation (select)
open NativeDisclosure (post localMap)
open Parity (combine)

local notation "Points" => (Fin (dimension k) → HelperEntropy.Image k) → HelperEntropy.Image k →
  Bits (dimension k) → Finset (Fin (dimension k))

def Clean (X : Obs) := select k X = fun _ ↦ false

def Preserves (A : Selector) :=
  ∀ X s X' s', Clean k X → Clean k X' → Shared k (A X s) X' X →
    Apart (A X s) s s' → A X' s' = A X s

def Available (a r b : ℕ) (I : Cells) :=
  b + I.card + 2^r * (2*bits+k) ≤ a * I.card

def Handles (a r : ℕ) (d : Family) (A : Selector) :=
  ∀ X s, Clean k X →
    ∃ (b : ℕ) (F : Obs → Ks → ℝ), Available k a r b (A X s) ∧ Random a b F ∧
      ∀ X' s', Clean k X' → Shared k (A X s) X' X → Apart (A X s) s s' →
        Pr[= true | d s' (save X')].toReal = F X' s'

/-- Once the common data are fixed, the parties see the whole
normalized key and the whole orientation vector, respectively.
The first may send a bit for one unit and the second for a units. -/
def Interactive (a r : ℕ) (d : Family) :=
  ∃ A : Selector, Preserves k A ∧ Handles k a r d A

def selection (Y : MapX) (v : channel) (A : Selector) : Points :=
  fun T z s ↦ A (Y T z) (v s)

theorem stable (Y : MapX) (hy : NativeRows.Local k Y) (hc : ∀ T z, Clean k (Y T z))
    (v : channel) (hv : localMap k v) (A : Selector) (ha : Preserves k A) :
    Stable k (selection k Y v A) := by
  intro T z s T' s' hT hs
  exact ha _ _ _ _ (hc _ _) (hc _ _) (hy _ T' T z hT) (hv _ _ _ hs)

variable {u : ℕ}

theorem free_rows (π : Shape u) (Y : MapX) (hy : NativeRows.Local k Y)
    (T : Tmat) (z : im) (U : Fin u → im) :
    Shared k (chosen π) (Y (T+insertRows π U) z) (Y T z) := by
  refine hy _ _ _ _ ?_
  intro i hi
  rw [Pi.add_apply,insert_outside π U i hi,add_zero]

theorem free_bits (π : Shape u) (v : channel) (hv : localMap k v)
    (y : Bits (N-u)) (x : Bits u) :
    Apart (chosen π) (v (put π y (fun _ ↦ false))) (v (put π y x)) := by
  exact hv _ _ _ (fun i hi ↦ outside π y _ _ i hi)

end

/-! ## The projection bound for a normalized key with adaptive interaction -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "half" => (1/2:ℝ)^k

local notation "channel" => Bits (dimension k) → Bits (dimension k)

local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "im" => HelperEntropy.Image k
local notation "Tmat" => Fin (dimension k) → HelperEntropy.Image k
local notation "MapX" => (Fin (dimension k) → HelperEntropy.Image k) → HelperEntropy.Image k →
  HelperEntropy.Observation k
local notation "Shape" u:arg => (Fin u ⊕ Fin (dimension k - u)) ≃ Fin (dimension k)
local notation "Selector" => HelperEntropy.Observation k → Bits (dimension k) → Finset (Fin (dimension k))
open NativeOrientation (select)
open NativeDisclosure (post localMap)
open Parity (combine)

variable {u a r : ℕ} {δ₀ : ℝ}

theorem section_bound (hr : 0 < r) (fit : Fit (2^r) a δ₀)
    (Y : MapX) (hy : NativeRows.Local k Y) (hc : ∀ T z, Clean k (Y T z))
    (v : channel) (hv : localMap k v) (A : Selector) (d : Family) (hd : Handles k a r d A)
    (π : Shape u) (T : Tmat) (z : im) (y : Bits (N-u))
    (hw : Within k (selection k Y v A) π T z y) :
    NativeRows.Pass r k (fun U x ↦
      Pr[= true | d (v (put π y x)) (save (Y (T + insertRows π U) z))].toReal) := by
  obtain ⟨b,F,hb,hF,he⟩ := hd (Y T z) (v (put π y (fun _ ↦ false))) (hc T z)
  unfold Within selection at hw
  simp only [hw] at hb he
  rw [Available,chosen_card] at hb
  have hh := NativeSparse.random_pass hr fit (image_covers k _) (NativeAux.image_card k) hb
    (hF.pull (fun U ↦ Y (T + insertRows π U) z) (fun x ↦ v (put π y x)))
  convert hh using 1
  funext U x
  exact he _ _ (hc _ _) (free_rows k π Y hy _ _ _) (free_bits k π v hv _ _)

theorem projected (hr : 0 < r) (fit : Fit (2^r) a δ₀)
    (Y : MapX) (hy : NativeRows.Local k Y) (hc : ∀ T z, Clean k (Y T z))
    (v : channel) (hv : localMap k v) (d : Family) (hd : Interactive k a r d) :
    NativeHybrid.error k (NativeCube.lowBits k r)
      (fun T z s ↦ Pr[= true | d (v s) (save (Y T z))].toReal) ≤ half := by
  obtain ⟨A,ha,h⟩ := hd
  apply compare k _ (NativeCube.representative k r) _ _ (stable k Y hy hc v hv A ha)
  exact fun π T z y hw ↦ section_bound k hr fit Y hy hc v hv A d h π T z y hw

def sample (b : Ks) (u : channel) (d : Family) : Family :=
  fun s ↦ post k b (d (combine (u s) b))

theorem accurate (hw : Wide k) (hr : 0 < r) (fit : Fit (2^r) a δ₀)
    (b : Ks) (u : channel) (hu : localMap k u) (d : Family) (hd : Interactive k a r d) :
    NativeRows.Accurate k r (NativeBias.pay k (sample k b u d)) half := by
  intro Y hy
  change NativeHybrid.error k (NativeCube.lowBits k r)
    (fun T z s ↦ NativeBias.pay k (sample k b u d) (Y T z) s) ≤ half
  simp only [NativeBias.pay,sample,post_score]
  exact projected k hr fit _ (prepare_local k hw _ Y hy)
    (fun _ _ ↦ NativeOrientation.select_normal k _) _ (NativeDisclosure.xor_local k u hu b) d hd

end

/-! ## Security for interactive disclosure on the original stored key -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k

local notation "zeroBatch" => Tangent.Twin.fixed (fresh k) (count k)
local notation "channel" => Bits (dimension k) → Bits (dimension k)

local notation "Family" => Bits (dimension k) → ViewObserver k
open NativeOrientation (select)
open NativeDisclosure (post localMap)
open Parity (combine)

local notation "Poly" => Polynomial ℕ

open NativeDisclosure (Families Safe Bounded Paid post_size safe_of_paid restored)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_blank)
open NativeMoment (order)
open NativeSparse (price_grows)

theorem observe_zero (s : Ks) (d : offer) :
    observe k d s (blank k) = score (NativeHints.translated k s 0) d := by
  rw [observe_blank,← NativeResize.query_fresh]
  apply congrArg (score (zeroBatch s))
  funext X
  simp only [NativeResize.query,add_zero,liftObserver]

theorem sample_size (b : Ks) (u : channel) (d : Family) (P : Poly)
    (hd : ∀ s, Mixture S (d s) (P.eval k)) (s : Ks) :
    Mixture S (sample k b u d s) ((NativeOrientation.charge + P).eval k) := by
  rw [Polynomial.eval_add]
  exact post_size k _ _ (hd _)

def Feasible (d : Family) :=
  ∃ (a r : ℕ) (η : ℝ), Interactive k a r d ∧ 0 < r ∧ Fit (2^r) a η ∧ Enough k r

theorem family_secure (hl : Hard dimension) (P : Poly) (d : Families) (hd : Bounded P d)
    (h : ∀ᶠ i in atTop, Feasible i (d i)) : Safe d := by
  obtain ⟨ε,he,hf⟩ := NativeHybrid.family_simulated hl (NativeOrientation.charge + P)
  refine safe_of_paid _ (negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible) ?_
  filter_upwards [wide,h,hf] with i hw hi hi'
  obtain ⟨a,r,η,hD,hr,hfit,hen⟩ := hi
  have hh (u : Bits (dimension i) → Bits (dimension i)) (hu : localMap i u) :
      Paid i u (d i) (ε i + (1/2:ℝ)^i) := by
    intro b
    have hx := hi' r hen (sample i b u (d i)) (sample_size i b u (d i) P (hd i)) _
      (NativeRows.Accurate.simulated i (accurate i hw hr hfit b u hu (d i) hD)) (blank i)
    simp only [NativeProtocol.gap,NativeProtocol.difference,observe_zero] at hx
    exact hx
  exact ⟨hh _ (NativeDisclosure.id_local i),hh _ (NativeDisclosure.false_local i)⟩

theorem original_secure (hl : Hard dimension) (P : Poly) (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Feasible i (restored i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  have he := family_secure hl (NativeFlip.cost P) (fun i ↦ restored i (d i))
    (fun i ↦ NativeDisclosure.restored_size i P (d i) (hd i)) h
  simpa only [Safe,NativeDisclosure.restored_eq] using he

def Guided (d : Family) := Interactive k (NativeSparse.price k) (2*order k) d

theorem feasible : ∀ᶠ i in atTop, ∀ d, Guided i d → Feasible i d := by
  filter_upwards [price_grows 2] with i hi
  intro d hd
  exact ⟨_,_,_,hd,Nat.mul_pos (by decide : 0 < 2) (NativeMoment.valid i).1,
    NativeSparse.fit i hi,(NativeMoment.valid i).2.1⟩

theorem guided_secure (hl : Hard dimension) (P : Poly) (d : Families) (hd : Bounded P d)
    (h : ∀ᶠ i in atTop, Guided i (d i)) : Safe d := by
  apply family_secure hl P d hd
  filter_upwards [feasible,h] with i hi hi'
  exact hi _ hi'

theorem guided_original (hl : Hard dimension) (P : Poly) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, Guided i (restored i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply original_secure hl P d hd
  filter_upwards [feasible,h] with i hi hi'
  exact hi _ hi'

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeWindow
