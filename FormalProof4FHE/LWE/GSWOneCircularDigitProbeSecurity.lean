import FormalProof4FHE.LWE.GSWOneCircularDigitProbeProtocol

/-! # Adaptive queries to the mask columns of the actual stored key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitProbe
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
open GSWQuadraticPreimageGSW
open NativeHints (address address_pair address_public address_body)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open DigitSlice (Flat face Relevant Needed ActiveBudget coefficient residual)
open DigitOwner (AtRow table)
open DigitStream (Machine Run visit finish nextState simulate send sendRight leftState
  columns changeMask localColumn)

/-! ## Arbitrary private memory on the full mask matrix -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

local notation "Input" => PlantedMasks.Mask k → ℝ

local notation "Observer" T:arg => Machine (Fin (count k))
  (Fin (dimension k) → ZMod (modulus k)) T

/-- Fix y before choosing the machine. The column side can use y
without charging it to the query. One word pays for the intersection. -/
def WithResponses (c : Col) (m : ℕ) (F : Input) :=
  ∃ (T : Type) (D : Observer T) (s : T) (a b v : ℕ), v*(b+a) + W ≤ m ∧ Link D c a b ∧
    ∀ A, ∃ L, Run D (columns k A) s L (F A) ∧ (F A ≠ 0 → L.count c ≤ v)

/-- The column side receives just its question. Only the querying party
gets all responses for free. The initial state may store them all. -/
def Private (c : Col) (m : ℕ) (F : Fun) :=
  ∃ (T : Type) (D : Observer T) (a b v : ℕ) (init : (Body) → T),
    v*(b+a) ≤ m ∧ Link D c a b ∧
    ∀ A y, ∃ L, Run D (columns k A) (init y) L (F (A,y)) ∧
      (F (A,y) ≠ 0 → L.count c ≤ v)

def Public (c : Col) (m : ℕ) (F : Fun) :=
  ∀ y, Ensemble (WithResponses k c m) (fun A ↦ F (A,y))

def PrivateCoins (c : Col) (m : ℕ) (F : Fun) :=
  Ensemble (Private k c m) F

theorem public_protocol (i : Pos) (c : Col) (j : ℕ) (A : Mask) (y : Body)
    {m : ℕ} {F : Fun} (h : Public k c m F) :
    NativeSparse.Random 1 m (table k F i c j A y) := by
  refine compose (h y) (changeMask k i c j A) ?_
  rintro G ⟨T,D,s,a,b,v,hv,hl,ht⟩
  have hr : Fintype.card R ≤ 2^W := by
    rw [ZMod.card,show modulus k = 2^W by unfold modulus width; rfl]
  exact enlarge (shared D c hr (fun z : Body ↦ z c) hl
    (fun z x ↦ columns k (changeMask k i c j A z x))
    (fun z ↦ columns k (A + patch k i z)) (localColumn k i c j A)
    (DigitStream.outside k i c j A) (DigitStream.inside k i c j A)
    (fun _ ↦ s) _ (fun _ _ ↦ ht _)) hv

def increment (c : Col) (j : ℕ) (A : Mask) (x : Ks) :=
  A + maskAt k c ((2:R)^j • (binaryEmbed x : V))

theorem private_protocol (c : Col) (j : ℕ) (A : Mask)
    {m : ℕ} {F : Fun} (h : PrivateCoins k c m F) :
    NativeSparse.Random 1 m (fun (y : Body) x ↦ F (increment k c j A x,y)) := by
  refine compose h (fun y x ↦ (increment k c j A x,y)) ?_
  rintro G ⟨T,D,a,b,v,init,hv,hl,ht⟩
  refine enlarge (direct D c hl (fun (_ : Body) x ↦ columns k (increment k c j A x))
    (fun _ ↦ columns k A) (fun x ↦ columns k (increment k c j A x) c)
    ?_ (fun _ _ ↦ rfl) init _ (fun _ _ ↦ ht _ _)) hv
  intro _ x t ht
  funext r
  simp [DigitStream.columns,increment,maskAt,ht]

theorem forget (c : Col) {m : ℕ} {F : Fun} (h : PrivateCoins k c m F) :
    Public k c (m+W) F := by
  obtain ⟨I,hI,p,G,hp,hs,ht,he⟩ := h
  intro y
  refine ⟨I,hI,p,fun i A ↦ G i (A,y),hp,hs,?_,fun _ ↦ he _⟩
  intro i
  obtain ⟨T,D,a,b,v,init,hv,hl,hd⟩ := ht i
  exact ⟨T,D,init y,a,b,v,Nat.add_le_add_right hv _,hl,fun A ↦ hd A y⟩

end

/-! ## Adaptive per-column communication with arbitrary internal memory -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Cells" => Finset (Fin (dimension k))
local notation "Fun" => HelperEntropy.Observation k → ℝ

def Served (F : Fun) (c : Col) (m : ℕ) := PrivateCoins k c m F ∨ Public k c m F

def Limited (F : Fun) (m : ℕ) :=
  ∀ i u d, Served k F (levelRow k (i,u) d) m

theorem owner (F : Fun) {m : ℕ} (h : Limited k F m) : DigitOwner.Fits k F m := by
  intro i u d j _ _
  rcases h i u d with ht|ht
  · left
    intro A y
    exact NativeDiagonal.random_energy ((private_protocol k _ j A ht).pull y id)
  right
  intro y A t
  exact NativeDiagonal.random_energy ((public_protocol k i _ j A y ht).pull t id)

theorem finite (χ : ProbComp R) (f : ViewObserver k)
    {m : ℕ} (hm : m + 2*k ≤ N) (h : Limited k (out k f) m) :
    advantage g N pub χ f ≤ residual k :=
  DigitOwner.bound k χ f hm (owner k _ h)

theorem unrestricted_state (χ : Noises) (f : Observers)
    (h : ∀ᶠ i in atTop, ∃ m, m + 2*i ≤ dimension i ∧ Limited i (out i (f i)) m) :
    Secure χ f := by
  apply DigitOwner.family
  filter_upwards [h] with i hi
  obtain ⟨m,hm,hf⟩ := hi
  exact ⟨m,hm,owner i _ hf⟩

def Interior (T : Cells) (F : Fun) (m : ℕ) :=
  ∀ i ∈ T, ∀ r ∈ T, i ≠ r → ∀ d, Served k F (levelRow k (i,r.succ) d) m

theorem block (T : Cells) (F : Fun) {m : ℕ} (h : Interior k T F m) :
    DigitBlock.Protocols k T F m := by
  intro i r hi hr hir d j _ _
  rcases h i hi r hr hir d with ht|ht
  · left
    exact fun A ↦ private_protocol k _ j A ht
  right
  exact ⟨i,.inl rfl,fun A y ↦ public_protocol k i _ j A y ht⟩

theorem eligible (T : Cells) (f : ViewObserver k) {d m : ℕ}
    (ht : d ≤ T.card) (hm : m + 2*k ≤ N) (h : Interior k T (out k f) m) :
    DigitBlock.Eligible k d f :=
  ⟨T,m,ht,hm,DigitBlock.via_protocols k T (block k T _ h)⟩

def Blocks (D : ℕ → ℕ) (f : Observers) :=
  ∀ᶠ i in atTop, ∃ (T : Finset (Fin (dimension i))) (m : ℕ),
    D i ≤ T.card ∧ m + 2*i ≤ dimension i ∧ Interior i T (out i (f i)) m

theorem parts {D : ℕ → ℕ} {P : Polynomial ℕ} {f : Observers}
    (hf : Small f P) (h : Blocks D f) : DigitBlock.Parts D f := by
  apply DigitBlock.one D P f hf
  filter_upwards [h] with i hi
  obtain ⟨T,m,ht,hm,hb⟩ := hi
  exact eligible i T _ ht hm hb

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (f : Observers)
    (hf : Small f P) (h : Blocks (fun i ↦ dimension (atRoot i)) f) :
    Secure fresh f :=
  DigitBlock.original hl f (parts hf h)

theorem interval (hl : Hard dimension) :
    ∃ D : ℕ → ℕ, IntervalDepth.Valid D ∧
      ∀ (P : Polynomial ℕ) (f : Observers), Small f P → Blocks D f → Secure IntervalCover.noise f := by
  obtain ⟨D,hd,ht⟩ := DigitBlock.interval hl
  exact ⟨D,hd,fun _ f hf h ↦ ht f (parts hf h)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitProbe
