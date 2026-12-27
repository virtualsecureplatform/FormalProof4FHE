import FormalProof4FHE.LWE.GSWOneCircularPivotalHybrid
import FormalProof4FHE.LWE.GSWOneCircularNativeJointSecurity

/-! # Interaction between a mask row and a single column digit -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Pivotal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

/-! ## Uniform loss and a rank allowance with exponent near the full secret length -/

section

variable (k : ℕ)
local notation "N" => dimension k

local notation "D₀" => dimension (atRoot k)

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

def cost := Nat.clog 2 (N+1)*D₀ + 2*k

def budget := 2^(N-cost k)

theorem price_le (hc : cost k ≤ N) :
    2*k ≤ N ∧ (N+1)^D₀*budget k ≤ 2^(N-2*k) := by
  unfold cost at hc
  refine ⟨by omega,?_⟩
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.le_pow_clog (by decide : 1 < 2) (N+1)) D₀)).trans ?_
  rw [budget,cost,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem full_rate (a : ℕ) : ∀ᶠ i in atTop, a*cost i ≤ dimension i := by
  filter_upwards [NativeJoint.room,RelativeMask.full_rate a] with i hi ht
  have hu : Nat.clog 2 (dimension i+1) ≤ width (atRoot i) := by
    refine ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hi).trans ?_
    have he := Mini.Remix.square_bound i
    exact le_trans (by omega : i ≤ atRoot i ^ 2)
      (Nat.pow_le_pow_left (Nat.le_succ (atRoot i)) 2)
  unfold cost
  refine le_trans (Nat.mul_le_mul_left a ?_) ht
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _).trans (Nat.le_add_right _ _)

theorem loss_small {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (loss i (ε i))) := by
  have h := negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible
  have ha := scaled ((Polynomial.X+1)^2) (negligible_ofReal_add h h)
  have ht := scaled rowPolynomial (negligible_ofReal_add ha ha)
  refine negligible_of_le ?_ ht
  intro i
  rw [loss,bill,rowPolynomial_eval,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one]
  exact le_rfl

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ σ, Allows i (D i) σ (budget i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  have ht : ∀ᶠ i in atTop, NativeHints.reserve i ≤
      (Finset.univ : Finset (Fin (dimension i))).card :=
    RelativeMask.all.mono fun i hi ↦ RelativeMask.reserve_le i _ hi
  rw [NativeHints.iff_internal hl P D hD (fun _ ↦ Finset.univ) ht]
  obtain ⟨ε,he,ha⟩ := BinaryAux.transfer dimension (fun _ ↦ le_rfl) hl P
  refine negligible_of_eventuallyLE ?_ (loss_small he)
  filter_upwards [ha,h,full_rate 1] with i hi hb hc
  obtain ⟨σ,hs⟩ := hb
  rw [one_mul] at hc
  obtain ⟨hn,hr⟩ := price_le i hc
  exact ENNReal.ofReal_le_ofReal (finite i (D i) σ (hi _ (hD i)) hs hn hr)

end

/-! ## Disjoint inputs with fixed public samples and responses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "Y" => Affine.Body k
local notation "RingK" => ZMod (modulus k)
local notation "t" => Nat.nthRoot 16 k

local notation "I" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "W" => width k
local notation "Sq" => Bits (dimension k) → Bits (dimension k) → ℝ

local notation "high" => NativeHints.upperPart k Finset.univ
local notation "Order" => Equiv.Perm (Fin (count k))

def shifted (σ : Order) (p : I) (c : Col) (l : ℕ) (X : Obs) (s x : Ks) :=
  X + row k p (earlier k σ c) s + RowColumn.change k c l x 0

theorem responses (σ : Order) (p : I) (c : Col) (l : ℕ) (X : Obs) (s x : Ks) :
    (shifted k σ p c l X s x).2 = X.2 := by
  simp [shifted,RowColumn.row,RowColumn.change,addAt]

theorem at_column (σ : Order) (p : I) (c : Col) (l : ℕ) (X : Obs) (s x : Ks) (i : I) :
    (shifted k σ p c l X s x).1 i c =
      X.1 i c + 2^l * binaryEmbed x i := by
  change X.1 i c + (Pi.single p (-earlier k σ c s c) : Fin N → RingK) i +
    (Pi.single c ((2:RingK)^l * binaryEmbed x i) : Y) c = _
  simp [disjoint]

theorem at_row (σ : Order) (p : I) (c : Col) (l : ℕ) (X : Obs) (s x : Ks)
    (u : Col) (hu : u ≠ c) :
    (shifted k σ p c l X s x).1 p u = X.1 p u - earlier k σ c s u := by
  change X.1 p u + (Pi.single p (-earlier k σ c s u) : Fin N → RingK) p +
    (Pi.single c ((2:RingK)^l * binaryEmbed x p) : Y) u = _
  simp [Pi.single_eq_of_ne hu,sub_eq_add_neg]

theorem elsewhere (σ : Order) (p : I) (c : Col) (l : ℕ) (X : Obs) (s x : Ks)
    (i : I) (u : Col) (hi : i ≠ p) (hu : u ≠ c) :
    (shifted k σ p c l X s x).1 i u = X.1 i u := by
  change X.1 i u + (Pi.single p (-earlier k σ c s u) : Fin N → RingK) i +
    (Pi.single c ((2:RingK)^l * binaryEmbed x i) : Y) u = _
  simp [Pi.single_eq_of_ne hu,Pi.single_eq_of_ne hi]

theorem unchanged (σ : Order) (p : I) (c : Col) (l : ℕ) (X : Obs) (s x : Ks)
    (i : I) (u : Col) (hu : u ≠ c) (hz : ∀ t' : Ks, high t' u = 0) :
    (shifted k σ p c l X s x).1 i u = X.1 i u := by
  by_cases he : i = p
  · subst i
    rw [at_row k σ p c l X s x u hu]
    simp [earlier,initial,hz]
  exact elsewhere k σ p c l X s x i u he hu

noncomputable def table (D : offer) (σ : Order) (p : I) (c : Col) (l : ℕ) (X : Obs) : Sq :=
  fun s x ↦ test k D (shifted k σ p c l X s x)

def Local (D : offer) (σ : Order) (P : (Sq) → Prop) :=
  ∀ c i j b, Active k c i j b → ∃ p, (p = i ∨ p = j) ∧
    ∀ l, b.val ≤ l → l < W → ∀ X, P (table k D σ p c l X)

def Ranked (D : offer) (σ : Order) :=
  Local k D σ (fun f ↦ (Matrix.of f).rank ≤ budget k)

def Interactive (D : offer) (σ : Order) :=
  Local k D σ (NativeSparse.Random 1 (N-cost k))

theorem rank (D : offer) (σ : Order) (h : Ranked k D σ) : Allows k D σ (budget k) := by
  intro c i j b hc
  obtain ⟨p,hp,ht⟩ := h c i j b hc
  exact ⟨p,hp,fun l hl hw ↦ RowColumn.via_rank k D c l _ (ht l hl hw)⟩

theorem random (D : offer) (σ : Order) (h : Interactive k D σ) :
    Allows k D σ (budget k) := by
  intro c i j b hc
  obtain ⟨p,hp,ht⟩ := h c i j b hc
  refine ⟨p,hp,fun l hl hw X ↦ ?_⟩
  rw [budget,Nat.cast_pow,Nat.cast_ofNat]
  exact NativeDiagonal.random_energy (ht l hl hw X)

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem by_rank (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ σ, Ranked i (D i) σ) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine original hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨σ,hσ⟩ := hi
  exact ⟨σ,rank i _ σ hσ⟩

theorem interactive (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ σ, Interactive i (D i) σ) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine original hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨σ,hσ⟩ := hi
  exact ⟨σ,random i _ σ hσ⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.Pivotal
