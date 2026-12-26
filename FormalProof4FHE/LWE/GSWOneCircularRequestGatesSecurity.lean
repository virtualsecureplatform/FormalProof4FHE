import FormalProof4FHE.LWE.GSWOneCircularRequestGatesStage
import FormalProof4FHE.LWE.GSWOneCircularNativeAdaptiveGates

/-! # Bounding both simulations from address and endpoint circuits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RequestGates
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
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open RowRequests
open IntervalCover.Circuit.Gates.Validation (every)

/-! ## Counting reported pairs that differ in a fixed secret -/

section

variable {X : Type} {S : Signals X} {r b n m t u l : ℕ}
local notation "Pool" => Fin l × Bool ↪ Fin n

def Endpoints (S : Signals X) (U : X → Pool) (r : ℕ) :=
  ∀ i j, Gate S (fun x ↦ U x i = j) r

def costBit (n r : ℕ) := search n (r+0+1)

theorem endpoint (U : X → Pool) (hu : Endpoints S U r) (s : Bits n) (i : Fin l × Bool) :
    Builds S {fun x ↦ s (U x i)} (costBit n r) :=
  (lookup (fun x ↦ U x i) (fun j _ ↦ s j = true) (hu i) (fun _ ↦ fixed _)).wire

def costPair (n r : ℕ) := costBit n r + costBit n r + 1

theorem different (U : X → Pool) (hu : Endpoints S U r) (s : Bits n) (i : Fin l) :
    Builds S {fun x ↦ decide (i ∈ NativeWord.ones (WordSwap.unequal (U x) s))}
      (costPair n r) := by
  have hh := combine (endpoint U hu s (i,false)) (endpoint U hu s (i,true)) (· ^^ ·)
  simpa [NativeWord.ones,WordSwap.unequal] using! hh

theorem counter_mono (h : l ≤ n) : NativeAdaptive.counter l r ≤ NativeAdaptive.counter n r := by
  unfold NativeAdaptive.counter adder
  gcongr

def reportCost (n r : ℕ) := NativeAdaptive.counter n (costPair n r) + 1

theorem count_pairs (U : X → Pool) (hu : Endpoints S U r) (hl : l ≤ n)
    (s : Bits n) (u : ℕ) :
    Builds S {fun x ↦ decide ((NativeWord.ones (WordSwap.unequal (U x) s)).card < u)}
      (reportCost n r) := by
  have hh := NativeAdaptive.count_gate
    (fun x ↦ NativeWord.ones (WordSwap.unequal (U x) s)) (different U hu s) u
  have hm := Gate.of_builds (hh.budget (counter_mono hl))
  exact (hm.neg.transport (q := fun x ↦
    (NativeWord.ones (WordSwap.unequal (U x) s)).card < u) (fun x ↦ by simp)).out

end

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open NativeWord (ones)
open WordSwap (unequal)
local notation "Report" => StoredParity.Circuit.View k →
  (Fin l × Bool ↪ Fin (dimension k))

variable {t : ℕ}

theorem pairs_le (U : Report) : l ≤ N := by
  have hh := Fintype.card_le_of_injective _ (U (save 0)).injective
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hh
  omega

theorem report_size (U : Report) (hu : Endpoints S U r) (s : Ks) (u : ℕ) :
    Builds S {fun x ↦ RowTransport.short k u (U x) s} (reportCost N r) :=
  count_pairs U hu (pairs_le k U) s u

end

/-! ## Polynomials for both tests from address and endpoint gates -/

section

variable {X : Type} {S : Signals X} {r b n m t u l : ℕ}

theorem feed_random {Y : Type} {T : Signals Y} {f : X → Y} {D : Y → ProbComp Bool}
    (h : Builds S (pull f T) r) (hd : Mixture T D b) :
    Mixture S (D ∘ f) (r+b) := by
  obtain ⟨I,inst,p,F,hp,ht,hf,he⟩ := hd
  exact ⟨I,inst,p,fun i ↦ F i ∘ f,hp,ht,fun i ↦ feed h (hf i),fun x ↦ he (f x)⟩

theorem mask_random {D : X → ProbComp Bool} (hd : Mixture S D b) {e : X → Bool}
    (h : Builds S {e} r) (y : Bool) :
    Mixture S (fun x ↦ if e x then pure y else if y then pure false else D x) (b+r+1) := by
  obtain ⟨I,inst,p,F,hp,ht,hf,he⟩ := hd
  let op := fun z w : Bool ↦ if w then y else if y then false else z
  refine ⟨I,inst,p,fun i x ↦ op (F i x) (e x),hp,ht,fun i ↦ combine (hf i) h op,?_⟩
  intro x
  cases ha : e x <;> cases y <;> simp [op,ha,← Finset.sum_mul,ht,he x]

theorem pure_random {f : X → Bool} (h : Builds S {f} r) (hr : r ≤ b) :
    Mixture S (fun x ↦ pure (f x)) b := by
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,fun _ ↦ zero_le_one,by simp,
    fun _ ↦ h.budget hr,?_⟩
  intro x
  simp

end

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open NativeWord (ones)
open WordSwap (unequal)
local notation "Report" => StoredParity.Circuit.View k →
  (Fin l × Bool ↪ Fin (dimension k))

variable {t : ℕ}

local notation "Reader" => StoredParity.Circuit.View k → (Fin t ↪ Fin (dimension k))

def cost (n m w r : ℕ) := simulation n m w r + (r+reportCost n r+1)

theorem efficient (D : offer) (a : Reader) (U : Report) (u : ℕ)
    (hd : Mixture S D r) (ha : Addresses S a r) (hu : Endpoints S U r) :
    RowRequests.Efficient k u (cost N M W r) D a U := by
  constructor
  · intro s
    exact pure_random (report_size k U hu s u) (by unfold cost; omega)
  intro s L _ y
  exact feed_random (view_size k a s L ha) (mask_random hd (report_size k U hu s u) y)

end

/-! ## Security with polynomial circuits for requests and the unused pairs -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open NativeWord (ones)
open WordSwap (unequal)

variable {t : ℕ}

open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def searchPoly (P : Polynomial ℕ) := size*(P+1+1)+1

noncomputable def price (P : Polynomial ℕ) :=
  let n := size
  let m := rowPolynomial
  let w := (Polynomial.X+1)^2
  let v := (n+1)*(m*w)*searchPoly (0+0+1)
  let z := searchPoly (P+0+1)
  let R := v+P
  let a := searchPoly (R+0+1) + (n*(0+(R+1)+1+1)+searchPoly (0+0+1)+1)+1
  let j := a+n*(a+1+0+1+1)+1+(n*(a+1+1)+R+1)+1
  let c := n*n*searchPoly (R+searchPoly (j+0+1)+1)
  let y := z+z+1
  let f := n*(n*(y+0+1)+n*(4*n+2))+n+1
  n*c+v+(P+f+1)

theorem price_eval (P : Polynomial ℕ) :
    (price P).eval k = cost N M W (P.eval k) := by
  simp only [price,searchPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_zero,Polynomial.eval_ofNat,
    size_eq,rowPolynomial_eval]
  rfl

/-- Circuits for the reader, each requested address and each endpoint
of its final report. No bound on the simulated tests is a premise. -/
def Reads (l r : ℕ) (D : offer) :=
  Mixture S D r ∧
    ∃ (t : ℕ) (a : O → (Fin t ↪ Fin N)) (U : O → (Fin l × Bool ↪ Fin N)),
      Protocol k D a U ∧ Addresses S a r ∧ Endpoints S U r

theorem realize (P : Polynomial ℕ) (D : offer) (u : ℕ) (h : Reads k l (P.eval k) D) :
    Realized k u l ((price P).eval k) D := by
  rw [price_eval]
  obtain ⟨hd,t,a,U,h,ha,hu⟩ := h
  exact ⟨t,a,U,h,efficient k D a U u hd ha hu⟩

theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hc : ∀ᶠ i in atTop, Reads i (RowSwap.pairs i d) (P.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply RowRequests.original d hd hl (price P) D
  filter_upwards [hc] with i hi
  exact realize i P (D i) _ hi

end

end FormalProof4FHE.LWE.GSWOneCircular.RequestGates
