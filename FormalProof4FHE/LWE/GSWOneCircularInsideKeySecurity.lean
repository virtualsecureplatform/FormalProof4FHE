import FormalProof4FHE.LWE.GSWOneCircularPairRaiseSecurity

/-! # A signed smaller-key game with only interior overlap counts -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.InsideKey

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open NativeAux (combined mix)
open JointCompression (Close)
open FreshEntropy (reserve)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open HelperEntropy (padding high high_bound modulus_split)
open NativeHints (penalty)
open BoundedMoment
open StoredParity.Circuit.Correction.Worst.Padding.Amplify (swapE)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open PairBalance (test)

open PairRaise (Pair standard inner Safe)

/-! ## Independent interior bits and an exact split of every overlap -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)

variable (T : Finset (Fin (dimension k)))
local notation "pt" => {i : Fin (dimension k) // i ∈ T}

local notation "inside" => {i : Fin (dimension k) // i ∈ T} → Bool
local notation "I" => Label k T
local notation "lens" d:arg => Fin d → Fin (T.card+1)

def assemble (l : I) (x : inside) : Ks := fun i ↦
  if h : i ∈ T then x ⟨i,h⟩ else l ⟨i,Finset.mem_compl.mpr h⟩

def restrict (s : Ks) : inside := fun i ↦ s i.val

theorem restrict_eq (l : I) (x : inside) : restrict k T (assemble k T l x) = x := by
  funext i
  simp [restrict,assemble,i.property]

theorem record_eq (l : I) (x : inside) : record k T (assemble k T l x) = l := by
  funext i
  simp [record,assemble,Finset.mem_compl.mp i.property]

def split : Ks ≃ I × (inside) where
  toFun s := (record k T s,restrict k T s)
  invFun p := assemble k T p.1 p.2
  left_inv := by
    intro s
    funext i
    by_cases hi : i ∈ T <;> simp [assemble,hi,record,restrict]
  right_inv := by
    rintro ⟨l,x⟩
    simp [restrict_eq,record_eq]

theorem uniform (f : Ks → ℝ) :
    (𝔼 s, f s) = 𝔼 l, 𝔼 x, f (assemble k T l x) := by
  rw [Fintype.expect_equiv (split k T) f (fun p ↦ f (assemble k T p.1 p.2))
    (fun s ↦ congrArg f ((split k T).left_inv s).symm)]
  rw [← Finset.univ_product_univ,Finset.expect_product]

def countOn (x y : inside) := ∑ i, (x i).toNat * (y i).toNat

theorem count_le (x y : inside) : countOn k T x y ≤ T.card := by
  refine le_trans (b := ∑ _i : pt, 1) (Finset.sum_le_sum fun i _ ↦ ?_) ?_
  · cases x i <;> cases y i <;> decide
  simp

def counts {d : ℕ} (C : Fin d → (inside)) (x : inside) : lens d :=
  fun j ↦ ⟨countOn k T x (C j),Nat.lt_succ_of_le (count_le k T _ _)⟩

def restore {d : ℕ} (C : mat d) (l : I) (a : lens d) : im d := fun j ↦
  Fin.ofNat (N+1) ((a j).val + countOn k Tᶜ l (record k T (C j)))

theorem total (s c : Ks) :
    NativeShort.overlap s c =
      countOn k T (restrict k T s) (restrict k T c) +
      countOn k Tᶜ (record k T s) (record k T c) := by
  rw [NativeShort.overlap,← Finset.sum_add_sum_compl T,
    Finset.sum_subtype T (p := fun i ↦ i ∈ T) (fun _ ↦ Iff.rfl),
    Finset.sum_subtype Tᶜ (p := fun i ↦ i ∈ Tᶜ) (fun _ ↦ Iff.rfl)]
  rfl

theorem code {d : ℕ} (C : mat d) (l : I) (x : inside) :
    BinaryAux.code C (assemble k T l x) =
      restore k T C l (counts k T (restrict k T ∘ C) x) := by
  funext j
  apply Fin.ext
  simp only [BinaryAux.code,restore,counts,Function.comp_apply,Fin.val_ofNat]
  have hh := total k T (assemble k T l x) (C j)
  rw [record_eq,restrict_eq] at hh
  rw [← hh,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (BinaryAux.overlap_le _ _))]

end

/-! ## A comparison with no secret bits outside the chosen positions -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "obs" => HelperEntropy.Observation k
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)

local notation "m" => atRoot k
variable (T : Finset (Fin (dimension k)))

local notation "vec" => Pair k T → ZMod (modulus (atRoot k))
local notation "raw" => Matrix {i : Fin (dimension k) // i ∈ T} (Pair k T)
  (ZMod (modulus (atRoot k)))

local notation "inside" => {i : Fin (dimension k) // i ∈ T} → Bool
local notation "I" => Label k T
local notation "lens" d:arg => Fin d → Fin (T.card+1)

abbrev Draw := (inside) → ProbComp (PairRaise.Batch k T)

def linear (x : inside) (C : raw) : vec := ∑ i, if x i then C i else 0

def quadratic (x : inside) : vec := fun p ↦
  if x p.val.1 = true ∧ x p.val.2 = true then -(2^PairRaise.base k) else 0

noncomputable def sample (z : (inside) → (vec)) : Draw k T := fun x ↦ do
  let C ← $ᵗ (raw)
  let e ← ProbComp.sampleIID (Fintype.card (Pair k T)) (NativeExtend.medium m)
  return (C,linear k T x C + z x + e ∘ Fintype.equivFin (Pair k T))

def extend (Z : Draw k T) : PairRaise.Law k T := Z ∘ restrict k T

theorem real : extend k T (sample k T (quadratic k T)) = standard k T (PairRaise.mark k T) := rfl

theorem blank_eq : extend k T (sample k T 0) = standard k T 0 := rfl

noncomputable def change (hk : m ≤ k) (D : offer) (A B : Draw k T) (x : inside) (v : obs) :=
  inner k T hk D (A x) v - inner k T hk D (B x) v

noncomputable def difference (hk : m ≤ k) (D : offer) (A B : Draw k T)
    {d : ℕ} (C : Fin d → (inside)) (V : lens d → obs) :=
  𝔼 x, change k T hk D A B x (V (counts k T C x))

def Bound (hk : m ≤ k) (d : ℕ) (D : offer) (A B : Draw k T) (δ : ℝ) :=
  ∀ (C : Fin d → (inside)) (V : lens d → obs), |difference k T hk D A B C V| ≤ δ

theorem decompose (hk : m ≤ k) (D : offer) (A B : Draw k T)
    {d : ℕ} (C : mat d) (V : I → im d → obs) :
    PairRaise.selected k T hk D (extend k T A) (extend k T B) C V =
      |𝔼 l, difference k T hk D A B (restrict k T ∘ C) (V l ∘ restore k T C l)| := by
  unfold PairRaise.selected
  rw [uniform k T]
  simp only [difference,change,extend,Function.comp_apply,record_eq,restrict_eq,code]

theorem safe {hk : m ≤ k} {D : offer} {A B : Draw k T}
    {d : ℕ} {δ : ℝ} (h : Bound k T hk d D A B δ) :
    Safe k T hk d D (extend k T A) (extend k T B) δ := by
  intro C V
  rw [decompose]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ h _ _)

theorem enough {hk : m ≤ k} {D : offer} {d : ℕ} {δ : ℝ}
    (h : Bound k T hk d D (sample k T (quadratic k T)) (sample k T 0) δ) :
    PairRaise.trial k T d D (standard k T (PairRaise.mark k T)) (standard k T 0) ≤ δ := by
  rw [PairRaise.trial,dite_eq_left hk]
  have ht := PairRaise.bound k T (safe k T h)
  rw [real,blank_eq] at ht
  exact ht

end

/-! ## Full fresh security from one signed short-key comparison -/

section

open PrecisionGates (twoWidths)
open InternalCounts (firstSet)
open Operational (Reusable Through)

def Game (k : ℕ) (D : ViewObserver k) (δ : ℝ) :=
  ∀ hk : atRoot k ≤ k, Bound k (firstSet k) hk (twoWidths (atRoot k)) D
    (sample k (firstSet k) (quadratic k (firstSet k))) (sample k (firstSet k) 0) δ

theorem original (hl : Hard twoWidths) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, Game i (D i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,ρ,he,hr,hh⟩ :=
    InternalCounts.bounds twoWidths PrecisionGates.twoWidths_fits hl P
  have hv := negligible_ofReal_add NativeHints.penalty_small (negligible_ofReal_add hr hr)
  have hw := negligible_ofReal_add NativeHints.penalty_small he
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hδ (negligible_ofReal_add hv (negligible_ofReal_add hw hw)))
  filter_upwards [hh,h,InternalCounts.first_size,smaller] with i hi hG ht hk
  apply ENNReal.ofReal_le_ofReal
  have hz := enough i (firstSet i) (hG hk)
  rw [PairRaise.trial,dite_eq_left hk] at hz
  have hx := PairRaise.finite i (firstSet i) hk hi.1 hi.2 (hD i) ht.ge
    (PairRaise.standard_valid i _ (PairRaise.mark i (firstSet i)))
    (PairRaise.standard_valid i _ 0)
  exact (sub_le_iff_le_add'.mp (abs_le.mp hx).2).trans (add_le_add hz le_rfl)

theorem combined (hl : Hard twoWidths) :
    Reusable fresh ∧ Through fresh 14 ∧
    ((∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
        ∀ᶠ i in atTop, Game i (D i) (δ i)) → Circular) := by
  obtain ⟨hr,ht⟩ := PrecisionGates.twoWidths_family hl
  refine ⟨hr,ht,fun h P D hD ↦ ?_⟩
  obtain ⟨δ,hδ,hg⟩ := h P D hD
  exact original hl P D hD δ hδ hg

end

end FormalProof4FHE.LWE.GSWOneCircular.InsideKey
