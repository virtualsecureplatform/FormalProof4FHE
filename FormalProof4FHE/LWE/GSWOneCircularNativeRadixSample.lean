import FormalProof4FHE.LWE.GSWOneCircularNativeRadixFlood

/-! # A single scalar sample and a change of input wires -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRadix
open Prediction

section

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy NativeHints
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "big" => ZMod ((modulus k)^(count k))
local notation "iid" => ProbComp.sampleIID (count k) (fresh k)
local notation "O" => StoredParity.Circuit.View k

local notation "Masks" => Fin (dimension k) → ZMod ((modulus k)^(count k))

abbrev Point := (Masks) × big
abbrev Test := Point k → ProbComp Bool

def maskMap : Mask ≃ (Masks) where
  toFun A i := pack (A i)
  invFun u := Matrix.of fun i ↦ unpack (u i)
  left_inv A := by ext i j; simp [unpack_pack]
  right_inv u := by funext i; exact pack_unpack _

def bundle : Obs ≃ Point k := Equiv.prodCongr (maskMap k) codec

def read (p : Point k) : O := save ((bundle k).symm p)
def write (v : O) : Point k := bundle k (readView (native k) (maskingView (native k) v))

theorem read_eq (u : Masks) (b : big) :
    read k (u,b) = save ((maskMap k).symm u,unpack b) := rfl

theorem write_read (p : Point k) : write k (read k p) = p := by
  simp only [write,read,readView_storeTranscript,Equiv.apply_symm_apply]

def dot (s : Ks) (u : Masks) : big := ∑ i, if s i then u i else 0

theorem dot_eq (s : Ks) (u : Masks) : dot k s u = binaryEmbed s ⬝ᵥ u := by
  simp only [dot,dotProduct,binaryEmbed]
  exact Finset.sum_congr rfl fun i _ ↦ by cases s i <;> simp

/-- One sample. The error is independent of both the uniform mask and
the secret and consists of the original independent interval digits. -/
def sample (P : Ks → big) : ProbComp (Point k) := do
  let s ← $ᵗ Ks
  let u ← $ᵗ (Masks)
  let e ← iid
  return (u,P s + dot k s u + pack e)

noncomputable def testAt (s : Ks) (a : big) (d : Test k) :=
  𝔼 u : Masks, expectation iid fun e ↦ Pr[= true | d (u,a + dot k s u + pack e)].toReal

theorem sample_score (P : Ks → big) (d : Test k) :
    score (sample k P) d = 𝔼 s, testAt k s (P s) d := by
  simp only [sample,Extrapolate.score,testAt,bind_assoc,expectation_pure,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

def summands (s : Ks) (A : Mask) (b : Body) : Option (Fin N) → (Body)
  | none => b
  | some i => if s i then A i else 0

theorem add_sum (s : Ks) (A : Mask) (b : Body) :
    ∑ i, summands k s A b i = binaryEmbed s ᵥ* A + b := by
  rw [Fintype.sum_option,add_comm]
  refine congrArg (· + b) ?_
  funext j
  simp only [Finset.sum_apply,summands,vecMul,dotProduct,binaryEmbed]
  exact Finset.sum_congr rfl fun i _ ↦ by cases s i <;> simp

theorem packed_sum (s : Ks) (A : Mask) (b : Body) :
    ∑ i, pack (summands k s A b i) = pack b + dot k s (maskMap k A) := by
  rw [Fintype.sum_option,dot]
  refine congrArg (pack b + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  change pack (if s i then A i else 0) = if s i then pack (A i) else 0
  cases s i <;> simp [pack,number]

noncomputable def loss (i : ℕ) :=
  Reduction.loss (count i) (wideRadius i) (retries i) (dimension i+1)

theorem loss_small : negligible (fun i ↦ ENNReal.ofReal (loss i)) := by
  apply GSWOneCircular.Mask.Transport.Flood.loss_negligible (fun i ↦ dimension i+1)
    Tangent.Clique.Direct.Flip.Original.size
  intro i
  rw [Tangent.Clique.Direct.Flip.Original.size_eq]
  exact Nat.le_mul_of_pos_right _ (by unfold GSWOneCircular.weight; positivity)

theorem compare (s : Ks) (b : Body) (D : offer) :
    |testAt k s (pack b) (D ∘ read k) - observeBody k D s b| ≤ loss k := by
  rw [body_formula,testAt,← Fintype.expect_equiv (maskMap k)
    (fun A ↦ expectation iid (fun e ↦
      Pr[= true | (D ∘ read k) (maskMap k A,pack b + dot k s (maskMap k A) + pack e)].toReal))
    _ (fun _ ↦ rfl)]
  apply NativeBias.uniform_average
  intro A
  have hh := flood (wideRadius k) (retries k) (summands k s A b)
    (fun c ↦ D (save (A,c)))
  rw [add_sum,packed_sum,Fintype.card_option,Fintype.card_fin] at hh
  simpa only [Function.comp_apply,read_eq,Equiv.symm_apply_apply,trial,PartialSearch.event,loss,fresh]
    using hh

end

/-! ## Changing representations costs no gates in either direction -/

section

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy NativeHints
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "q" => modulus k
local notation "big" => ZMod ((modulus k)^(count k))
local notation "O" => StoredParity.Circuit.View k

local notation "Idx" => Option (Fin N) × Fin M × Fin W
local notation "scalar" => (NativeRadix.read k)

theorem read_write (v : O) : read k (write k v) = v := by
  simp only [write,read,Equiv.symm_apply_apply,roundtrip]

def inputs := pull scalar S

def wire (i : Idx) (p : Point k) :=
  let a := match i.1 with
    | none => p.2
    | some r => p.1 r
  a.val.testBit (i.2.2.val + W*i.2.1.val)

/-- The packed observer has the usual individual bits of every scalar
as inputs. Their indices are grouped into blocks of the native width. -/
theorem wires : inputs k = Set.range (wire k) := by
  unfold NativeRadix.inputs StoredParity.Circuit.wires stored pull batch
  rw [Set.image_image,← Set.range_comp]
  congr 1
  funext i p
  have hq : q = 2^W := by unfold modulus; rfl
  have hb (z : big) (j : Fin M) (l : Fin W) :
      (word W (unpack z j)).getLsbD l.val = z.val.testBit (l.val + W*j.val) := by
    rw [← bit hq z j l]
    rw [word,BitVec.getLsbD_ofNat,decide_eq_true l.isLt,Bool.true_and]
  simp only [Function.comp_apply,read,readView_storeTranscript]
  rcases i with ⟨_|r,j,l⟩
  · exact hb p.2 j l
  exact hb (p.1 r) j l

theorem write_inputs : pull (write k) (inputs k) = S := by
  unfold NativeRadix.inputs pull
  rw [Set.image_image]
  simp only [Function.comp_def,read_write,Set.image_id']

theorem subst {α β : Type} (X : Signals α) (f : β → α)
    (d : α → ProbComp Bool) {a : ℕ} (h : Mixture X d a) :
    Mixture (pull f X) (d ∘ f) a := by
  obtain ⟨I,hI,p,g,hp,ht,hg,he⟩ := h
  refine ⟨I,hI,p,fun i ↦ g i ∘ f,hp,ht,?_,fun _ ↦ he _⟩
  intro i
  have hx := (hg i).subst f
  rw [show pull f {g i} = {g i ∘ f} from Set.image_singleton] at hx
  exact hx

theorem read_size (D : offer) {a : ℕ} (hd : Mixture S D a) :
    Mixture (inputs k) (D ∘ read k) a := NativeRadix.subst _ _ _ hd

theorem write_size (D : Test k) {a : ℕ} (hd : Mixture (inputs k) D a) :
    Mixture S (D ∘ write k) a := by
  rw [← write_inputs]
  exact NativeRadix.subst _ _ _ hd

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRadix
