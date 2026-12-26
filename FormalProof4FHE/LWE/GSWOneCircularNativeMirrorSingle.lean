import FormalProof4FHE.LWE.GSWOneCircularNativeMirrorGadget

/-! # Changing one top bit at an arbitrary position in a genuine key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMirror
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeXor (Fits val bit)
open GSWBinaryRandomization (Monomial monomialValue)
open NativeClique (addPair outcome)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open GSWQuadraticPreimageGSW

/-! ## Transport of stable translations across arbitrary columns -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "row" => publicColumn (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k)))

local notation "S" => StoredParity.Circuit.wires k
local notation "Raw" => HelperEntropy.Observation k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeShift (shifted shifted_gates shift_ideal)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativePublic (permute bump permute_bump owner correction lifted switch)
local notation "Col" => Fin (count k)
local notation "π" a:arg j:arg => Equiv.swap (row a) j
local notation "mark" => stamp (native k) (publicSamples k)
local notation "lift" => liftObserver (native k) (dimension k) (publicSamples k)
local notation "law" => NativePublic.run (fresh k)

theorem expand (f : ViewObserver k) (z : Raw) :
    value k f z = 𝔼 s, law s (mark s + z) (lift f) := by
  simp only [value,NativePublic.real_eq,NativePublic.run,liftObserver,shifted,unpack,
    readView_storeTranscript,add_assoc]

def test (f : ViewObserver k) (a : Fin pub) (j : Col) (b : Bool) (v : Body) :=
  lifted k (π a j) (NativePublic.offset (owner k j) b v + correction k a j b) f

theorem test_size (P : Polynomial ℕ) (f : ViewObserver k) (hf : Mixture S f (P.eval k))
    (a : Fin pub) (j : Col) (b : Bool) (v : Body) :
    Mixture S (test k f a j b v) ((queryPoly P).eval k) :=
  NativePublic.gates k P f hf _ _

theorem switch_value (f : ViewObserver k) (a : Fin pub) (j : Col) (z : Raw) :
    2 * (𝔼 b, 𝔼 v, value k (test k f a j b v) z) =
      value k f (permute (π a j) z) + score idealView f := by
  simp only [expand,test,NativePublic.lifted_eq,NativePublic.ideal_eq]
  conv_lhs => rhs; arg 2; ext b; rw [Finset.expect_comm]
  rw [Finset.expect_comm,Finset.mul_expect]
  conv_rhs => rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty
    (score ($ᵗ Raw) (lift f))]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [switch,NativePublic.permute_add,add_right_comm (permute (π a j) (mark s))
    (permute (π a j) z),NativePublic.correct]

theorem swap_bound (f : ViewObserver k) (a : Fin pub) (j : Col) (z : Raw) :
    ∃ (b : Bool) (v : Body),
    dist k f (permute (π a j) z) ≤ 2 * dist k (test k f a j b v) z := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun x : Bool × Body ↦ dist k (test k f a j x.1 x.2) z) Finset.univ_nonempty
  refine ⟨x.1,x.2,?_⟩
  have h0 : permute (π a j) (0 : Raw) = 0 := rfl
  unfold dist
  conv_lhs => arg 1; rhs; rw [← h0]
  rw [← add_sub_add_right_eq_sub _ _ (score idealView f),
    ← switch_value,← switch_value,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_)
  exact hx (b,v) (Finset.mem_univ _)

abbrev MapCol := ∀ i, Fin (count i)

theorem swap (a : NativePublic.Index) (j : MapCol) (Z : MapRaw) (h : Stable Z) :
    Stable (fun i ↦ permute (Equiv.swap (publicColumn (native i)
      (n := dimension i) (a i)) (j i)) (Z i)) := by
  intro P f hf
  choose b v hv using fun i ↦ swap_bound i (f i) (a i) (j i) (Z i)
  have ht : Small (fun i ↦ test i (f i) (a i) (j i) (b i) (v i)) (queryPoly P) :=
    fun i ↦ test_size i P _ (hf i) _ _ _ _
  refine negligible_of_le ?_ (scaled 2 (h _ _ ht))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact hv i

end

/-! ## The most significant bit of any one mask or response -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)
local notation "Raw" => HelperEntropy.Observation k

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

local notation "Pair" => Fin (dimension k) × Fin (dimension k)

local notation "fullVec" => binaryEmbed («R» := ZMod (modulus k)) (fun _ : Fin (dimension k) ↦ true)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeShift (shifted shifted_gates shift_ideal)

local notation "hi" => ((modulus k / 2 : ℕ) : ZMod (modulus k))

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativePublic (permute bump permute_bump owner correction lifted switch)
local notation "Col" => Fin (count k)
local notation "π" a:arg j:arg => Equiv.swap (row a) j

def top (j : Col) : Body := Pi.single j hi

def single (p : Pos) (j : Col) : Raw := (NativeFixedBody.patch k p (top k j),0)

theorem single_mask (p u : Pos) (j c : Col) :
    (single k p j).1 u c = if u = p ∧ c = j then hi else 0 := by
  change (Pi.single p ((Pi.single j hi : Body) c) : Fin N → R) u = _
  simp only [Pi.single_apply]
  split_ifs <;> grind

theorem single_sum (p : Pos) (j : Col) :
    fullVec ᵥ* (single k p j).1 = top k j :=
  NativeFixedBody.inserted k p _ rfl _

theorem back (a : Fin pub) (j : Col) :
    permute (π a j) ((0,top k j) : Raw) = (0,high k a) := by
  rw [Equiv.swap_comm]
  exact permute_bump _ _ _

theorem of_column (hl : Hard dimension) (j : MapCol)
    (h : Stable (fun i ↦ (0,top i (j i)))) : Circular := by
  have ht := swap NativePublic.first j _ h
  simp_rw [back] at ht
  exact of_response hl NativePublic.first ht

theorem circular_iff_response (hl : Hard dimension) (j : MapCol) :
    Circular ↔ Stable (fun i ↦ (0,top i (j i))) :=
  ⟨fun hc ↦ stable_of_circular hl hc _,of_column hl j⟩

theorem circular_iff_single (hl : Hard dimension) (p : MapPos) (j : MapCol) :
    Circular ↔ Stable (fun i ↦ single i (p i) (j i)) := by
  refine ⟨fun hc ↦ stable_of_circular hl hc _,fun h ↦ of_column hl j ?_⟩
  have ht := stable_neg _ (stable_body (fun i ↦ (single i (p i) (j i)).1) h)
  simpa only [Prod.neg_mk,neg_zero,neg_neg,single_sum] using ht

attribute [local instance] NativeFlip.dim_ne

def selected (d : Fin Wg) (p : Pair) : Raw :=
  single k p.2 (levelRow k (p.1,p.2.succ) d)

theorem circular_iff_hidden (hl : Hard dimension) (d : ∀ i, Fin (native i).levels) :
    Circular ↔ Hidden (I := PairAt) (fun i ↦ selected i (d i)) := by
  refine ⟨fun hc ↦ hide _ (fun _ ↦ stable_of_circular hl hc _), fun h ↦ ?_⟩
  have hc (i : ℕ) : Fintype.card (PairAt i) ≤ (size^2).eval i := by
    simp [PairAt,size_eq,sq]
  exact (circular_iff_single hl (fun _ ↦ 0)
    (fun i ↦ levelRow i (0,(0 : Fin (dimension i)).succ) (d i))).mpr
    (reveal _ _ hc h (fun _ ↦ (0,0)))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMirror
