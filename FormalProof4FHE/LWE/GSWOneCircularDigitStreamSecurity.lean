import FormalProof4FHE.LWE.GSWOneCircularDigitStreamMachine

/-! # Security against memory-bounded observation of the complete stored key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitStream
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open NativeSparse (Tree Random)
open DigitSlice (Observers Noises Secure maskAt)
open IntervalBits (out)
open NativeFixedBody (patch)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

/-! ## Protocols for adaptive mask queries with the responses shared -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)

local notation "Input" => PlantedMasks.Mask k → ℝ
local notation "Device" w:arg => Machine (Fin (count k))
  (Fin (dimension k) → ZMod (modulus k)) (Bits w)

def columns (A : Mask) (c : Col) : V := fun i ↦ A i c

/-- The visit limit is required on nonzero output paths only. Every run
must terminate, including the paths that output zero. -/
def Single (c : Col) (w v : ℕ) (F : Input) :=
  ∃ D : Device w, ∀ A, ∃ L, Run D (columns k A) D.start L (F A) ∧
    (F A ≠ 0 → L.count c ≤ v)

def Coins (c : Col) (w v : ℕ) (F : Input) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (G : I → (Input)),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Single k c w v (G i)) ∧
    ∀ A, F A = ∑ i, p i * G i A

def changeMask (i : Pos) (c : Col) (j : ℕ) (A : Mask) (z : Body) (x : Ks) :=
  A + maskAt k c ((2:R)^j • (binaryEmbed x : V)) + patch k i z

def localColumn (i : Pos) (c : Col) (j : ℕ) (A : Mask) (a : R) (x : Ks) : V :=
  columns k A c + (2:R)^j • (binaryEmbed x : V) + Pi.single i a

theorem outside (i : Pos) (c : Col) (j : ℕ) (A : Mask) (z : Body) (x : Ks)
    (a : Col) (ha : a ≠ c) :
    columns k (changeMask k i c j A z x) a = columns k (A + patch k i z) a := by
  funext t
  simp [columns,changeMask,maskAt,ha]

theorem inside (i : Pos) (c : Col) (j : ℕ) (A : Mask) (z : Body) (x : Ks) :
    columns k (changeMask k i c j A z x) c = localColumn k i c j A (z c) x := by
  funext t
  simp [columns,changeMask,maskAt,localColumn,patch]

def cost (w v : ℕ) := v*(w+w) + W

theorem single (i : Pos) (c : Col) (j : ℕ) (A : Mask) {w v : ℕ}
    {F : Input} (h : Single k c w v F) :
    Tree 1 (cost k w v) (fun z x ↦ F (changeMask k i c j A z x)) := by
  obtain ⟨D,hD⟩ := h
  have hw : Fintype.card (Bits w) ≤ 2^w := by simp
  have hr : Fintype.card R ≤ 2^W := by
    rw [ZMod.card,show modulus k = 2^W by unfold modulus width; rfl]
  exact one_column D c hw v hr (fun z : Body ↦ z c)
    (fun z x ↦ columns k (changeMask k i c j A z x))
    (fun z ↦ columns k (A + patch k i z)) (localColumn k i c j A)
    (outside k i c j A) (inside k i c j A) _ (fun z x ↦ hD _)

theorem coins (i : Pos) (c : Col) (j : ℕ) (A : Mask) {w v : ℕ}
    {F : Input} (h : Coins k c w v F) :
    NativeSparse.Random 1 (cost k w v) (fun z x ↦ F (changeMask k i c j A z x)) := by
  obtain ⟨I,hI,p,G,hp,hs,ht,he⟩ := h
  exact ⟨I,hI,p,fun r z x ↦ G r (changeMask k i c j A z x),hp,hs,
    fun r ↦ single k i c j A (ht r),fun _ _ ↦ he _⟩

end

/-! ## An unconditional memory and visit bound for the whole GSW game -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Level" => Fin Wg
local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "Input" => PlantedMasks.Mask k → ℝ
local notation "Device" w:arg => Machine (Fin (count k))
  (Fin (dimension k) → ZMod (modulus k)) (Bits w)

/-- Shared information includes the entire response vector. Only the
visits to control columns are charged. A different implementation can
be used to certify each column. -/
def Access (F : Fun) (w v : ℕ) :=
  ∀ (i : Pos) (u : Fin (N+1)) (d : Level) (y : Body),
    Coins k (levelRow k (i,u) d) w v (fun A ↦ F (A,y))

/-- One randomized observer for all columns, given unrestricted access
to the response vector. Randomness and the transition functions can
depend on that vector. -/
def Reads (F : Fun) (w v : ℕ) :=
  ∀ y : Body, ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (G : I → (Input)),
    (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
    (∀ r, ∃ D : Device w, ∀ A, ∃ L, Run D (columns k A) D.start L (G r A) ∧
      (G r A ≠ 0 → ∀ i u d, L.count (levelRow k (i,u) d) ≤ v)) ∧
    ∀ A, F (A,y) = ∑ r, p r * G r A

theorem access {F : Fun} {w v : ℕ} (h : Reads k F w v) :
    Access k F w v := by
  intro i u d y
  obtain ⟨I,hI,p,G,hp,hs,ht,he⟩ := h y
  refine ⟨I,hI,p,G,hp,hs,?_,he⟩
  intro r
  obtain ⟨D,hD⟩ := ht r
  refine ⟨D,?_⟩
  intro A
  obtain ⟨L,hL,hv⟩ := hD A
  exact ⟨L,hL,fun hg ↦ hv hg i u d⟩

theorem interactive {F : Fun} {w v : ℕ} (h : Access k F w v) :
    DigitOwner.Interactive k F (cost k w v) := by
  intro i u d j _ _ A y
  exact coins k i _ j A (h i u d y)

theorem bound (χ : ProbComp R) (f : ViewObserver k) {w v : ℕ}
    (hw : cost k w v + 2*k ≤ N) (h : Access k (out k f) w v) :
    advantage g N pub χ f ≤ DigitSlice.residual k :=
  DigitOwner.bound k χ f hw (DigitOwner.via_protocol k _ (interactive k h))

theorem room {w v : ℕ} (h : v*w + (k+1)^2 ≤ (k+1)^5) :
    cost k w v + 2*k ≤ N := by
  change v*(w+w) + (k+1)^2 + 2*k ≤ 2*(k+1)^5 * 1
  rw [Nat.mul_add,Nat.mul_one]
  nlinarith [Nat.zero_le (k^2)]

def Limited (f : Observers) :=
  ∀ᶠ i in atTop, ∃ w v, cost i w v + 2*i ≤ dimension i ∧ Access i (out i (f i)) w v

theorem family (χ : Noises) (f : Observers) (h : Limited f) : Secure χ f := by
  refine negligible_of_eventuallyLE ?_ DigitSlice.small
  filter_upwards [h] with i hi
  obtain ⟨w,v,hw,hf⟩ := hi
  exact ENNReal.ofReal_le_ofReal (bound i (χ i) _ hw hf)

theorem of_reads (χ : Noises) (f : Observers)
    (h : ∀ᶠ i in atTop, ∃ w v, v*w + (i+1)^2 ≤ (i+1)^5 ∧ Reads i (out i (f i)) w v) :
    Secure χ f := by
  apply family
  filter_upwards [h] with i hi
  obtain ⟨w,v,hw,hf⟩ := hi
  exact ⟨w,v,room i hw,access i hf⟩

theorem original (f : Observers)
    (h : ∀ᶠ i in atTop, Reads i (out i (f i)) ((i+1)^4) i) : Secure fresh f := by
  apply of_reads
  filter_upwards [h] with i hi
  refine ⟨_,_,?_,hi⟩
  have he : (i+1)^2 ≤ (i+1)^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitStream
