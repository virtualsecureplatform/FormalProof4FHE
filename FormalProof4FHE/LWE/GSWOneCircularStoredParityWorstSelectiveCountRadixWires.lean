import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixLaw

/-! # Reducing the modulus of the full fresh batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

theorem cut_le : L ≤ width k := Nat.sub_le _ _

def upper (d : Fin w) : Fin (width k) := ⟨d.val + L,by have := d.isLt; omega⟩

theorem down_bit (x : R) (d : Fin w) :
    (word w (downWord k x)).getLsbD d.val =
      (word (width k) x).getLsbD (upper k d).val := by
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true d.isLt,decide_eq_true (upper k d).isLt,
    Bool.true_and]
  rw [downWord,ZMod.val_natCast,show D = 2^w by rfl,Nat.testBit_mod_two_pow,
    decide_eq_true d.isLt,Bool.true_and,show W = 2^L from rfl,Nat.testBit_div_two_pow]
  rfl

theorem up_bit (x : S) (d : Fin (width k)) (hd : L ≤ d.val) :
    (word (width k) (upWord k x)).getLsbD d.val =
      (word w x).getLsbD (d.val-L) := by
  let a : Fin w := ⟨d.val-L,by have := d.isLt; omega⟩
  have h : downWord k (upWord k x) = x := by
    simpa using down_up_low k x 0 (chunk_pos k)
  have he := down_bit k (upWord k x) a
  rw [h,show upper k a = d from Fin.ext (Nat.sub_add_cancel hd)] at he
  exact he.symm

def readSmall (v : View k) := shrink k (read v)
def storeSmall (X : SmallBatch) := save (liftSmall k X)

theorem read_small_wires :
    Builds (Circuit.wires k) (pull (readSmall k) (batch D N M w)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨i,j,d⟩,rfl⟩,rfl⟩
  refine ⟨_,⟨(i,j,upper k d),rfl⟩,?_⟩
  funext v
  cases i <;> exact (down_bit k _ d).symm

theorem store_small_wires :
    Builds (batch D N M w) (pull (storeSmall k) (topWires k)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨i,j,d⟩,hd,rfl⟩,rfl⟩
  change L ≤ d.val at hd
  let a : Fin w := ⟨d.val-L,by have := d.isLt; omega⟩
  refine ⟨(i,j,a),?_⟩
  funext X
  simp only [storeSmall,Function.comp_apply,unpack,readView_storeTranscript]
  cases i <;> exact (up_bit k _ d hd).symm

theorem builds_agree {A : Type} {U V : Signals A} {n : ℕ} (h : Builds U V n)
    (x y : A) (he : ∀ g ∈ U, g x = g y) : ∀ g ∈ V, g x = g y := by
  induction h with
  | wires ha => exact fun g hg ↦ he g (ha hg)
  | constant => rintro _ rfl; rfl
  | gate ha hb g =>
    rintro _ rfl
    exact congrArg₂ g (he _ ha) (he _ hb)
  | parallel _ _ ha hb =>
    rintro g (hg|hg)
    · exact ha he g hg
    exact hb he g hg
  | series _ _ ha hb => exact hb (ha he)
  | budget _ _ ih => exact ih he

theorem top_roundtrip {b : ℕ} (hf : TopFits k f b) (X : Batch k) :
    f (storeSmall k (shrink k X)) = f (save X) := by
  funext i
  refine builds_agree (hf i) _ _ ?_ _ (Set.mem_singleton _)
  rintro _ ⟨⟨a,j,d⟩,hd,rfl⟩
  change L ≤ d.val at hd
  cases a <;> simp only [storeSmall,unpack,readView_storeTranscript,liftSmall,shrink,
    bit,upMask,downMask,Matrix.of_apply,Function.comp_apply,up_splice,splice_word,
    ite_eq_right (not_lt.mpr hd)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
