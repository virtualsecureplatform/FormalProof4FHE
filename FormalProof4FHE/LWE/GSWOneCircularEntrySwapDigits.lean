import FormalProof4FHE.LWE.GSWOneCircularEntrySwapCriterion
import FormalProof4FHE.LWE.GSWOneCircularIntervalBitsCarry

/-! # Permutations of the mask bits of an arbitrary column -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.EntrySwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)
open NativeBias (uniform_average)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativePublic (run rowMask)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeHints (observeBody)
open NativeMirror (MapPos MapCol top single shift_save)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeXor (Fits)
open GSWBinaryRandomization (Monomial monomialValue)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "q" => modulus k
local notation "Col" => Fin (count k)
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "Body" => Correction.Affine.Body k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "Pos" => Fin (dimension k)
local notation "R" => ZMod (modulus k)
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "hi" => ((modulus k / 2 : ℕ) : ZMod (modulus k))

local notation "Digit" => Fin (width k)
local notation "Slot" => Fin (dimension k) × Fin (width k)
local notation "Shuffle" => Equiv.Perm (Fin (dimension k) × Fin (width k))
local notation "readWord" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word (width k)
open IntervalBits (bitAt bit_add toggle)

theorem positive : 0 < W := by
  change 0 < (k+1)^2
  positivity

def last : Digit := ⟨W-1,Nat.sub_lt (positive k) (by decide)⟩

noncomputable def digits : R ≃ Bits W :=
  Equiv.ofBijective (fun x i ↦ (readWord x).getLsbD i.val) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · exact fun _ _ h ↦ word_ext (show q = 2^W by unfold modulus; rfl) (congrFun h)
    rw [ZMod.card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    unfold modulus
    rfl

theorem as_bit (x : R) (a : Digit) :
    digits k x a = bitAt k x a.val := by
  change (readWord x).getLsbD a.val = _
  simp only [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.word,BitVec.getLsbD_ofNat,
    decide_eq_true a.isLt,Bool.true_and,bitAt]

theorem add_bit (x : R) (a : Digit) :
    digits k (x + hi) a = if a = last k then !(digits k x a) else digits k x a := by
  have hq : q = 2^W := by unfold modulus; rfl
  have hh : hi = (2:R)^(last k).val := by
    rw [(NativeHalf.even_of_width hq (positive k)).2,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [hh,as_bit,as_bit]
  by_cases ha : a = last k
  · rw [ite_eq_left ha,ha,toggle k x (last k).isLt]
  rw [ite_eq_right ha,bit_add k x (last k).isLt a.isLt]
  have ht : a.val < (last k).val := by
    have hn : a.val ≠ (last k).val := fun e ↦ ha (Fin.ext e)
    unfold last at *
    simp only at *
    omega
  exact Nat.testBit_two_pow_add_gt ht _

noncomputable def orders (c : Col) (X : Obs) : (Slot) → Bool :=
  fun t ↦ digits k (X.1 t.1 c) t.2

theorem orders_at (c : Col) (X : Obs) (i : Pos) (t : Slot) :
    orders k c (X + single k i c) t =
      if t = (i,last k) then !(orders k c X t) else orders k c X t := by
  rcases t with ⟨a,b⟩
  by_cases h : a = i
  · subst a
    simp [orders,NativeMirror.single_mask,add_bit]
  simp [orders,NativeMirror.single_mask,h]

noncomputable def permute (c : Col) (π : Shuffle) (X : Obs) : Obs :=
  (fun i j ↦ if j = c then
    (digits k).symm (fun a ↦ orders k c X (π (i,a))) else X.1 i j,
   X.2)

theorem permute_at (c : Col) (π : Shuffle) (X : Obs) (t : Slot) :
    orders k c (permute k c π X) t = orders k c X (π t) := by
  simp [orders,permute]

theorem permute_out (c : Col) (π : Shuffle) (X : Obs) (i : Pos) (j : Col) (h : j ≠ c) :
    (permute k c π X).1 i j = X.1 i j := by simp [permute,h]

theorem equal_on (c : Col) (X Y : Obs) (h : ∀ t, orders k c X t = orders k c Y t)
    (ho : ∀ i j, j ≠ c → X.1 i j = Y.1 i j) (hb : X.2 = Y.2) : X = Y := by
  refine Prod.ext (Matrix.ext ?_) hb
  intro i j
  by_cases he : j = c
  · subst j
    exact (digits k).injective (funext fun a ↦ h (i,a))
  exact ho i j he

theorem permute_inverse (c : Col) (π : Shuffle) (X : Obs) :
    permute k c π.symm (permute k c π X) = X := by
  refine equal_on k c _ _ ?_ ?_ rfl
  · intro t
    rw [permute_at,permute_at,Equiv.apply_symm_apply]
  intro i j hj
  rw [permute_out k _ _ _ _ _ hj,permute_out k _ _ _ _ _ hj]

theorem permute_away (c : Col) (π : Shuffle) (j : Pos) (X : Obs) (v : Body) (hv : v c = 0) :
    permute k c π (X + addRow k j v) = permute k c π X + addRow k j v := by
  refine equal_on k c _ _ ?_ ?_ rfl
  · have he (Y : Obs) (t) : orders k c (Y + addRow k j v) t = orders k c Y t := by
      simp [orders,addRow,rowMask,hv]
    intro t
    rw [permute_at,he,he,permute_at]
  intro i a ha
  simp only [permute_out k _ _ _ _ _ ha,Prod.fst_add,Matrix.add_apply]

theorem permute_send (c : Col) (π : Shuffle) (i j : Pos)
    (hp : π (i,last k) = (j,last k)) (X : Obs) :
    permute k c π (X + single k j c) = permute k c π X + single k i c := by
  refine equal_on k c _ _ ?_ ?_ rfl
  · intro t
    rw [permute_at,orders_at,orders_at,permute_at,← hp]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  intro u a ha
  simp only [permute_out k _ _ _ _ _ ha,Prod.fst_add,Matrix.add_apply,
    NativeMirror.single_mask,ha,and_false,ite_false]

theorem wires (c : Col) (π : Shuffle) :
    BatchSize S W (fun Y : O ↦ permute k c π (readRaw Y)) 0 := by
  have hu := NativeHints.load_size k
  constructor
  · intro i j
    by_cases hc : j = c
    · subst j
      refine .wires ?_
      rintro _ ⟨a,rfl⟩
      let t := π (i,a)
      refine ⟨_,⟨(some t.1,c,t.2),rfl⟩,?_⟩
      exact funext fun X ↦ (permute_at k c π (readRaw X) (i,a)).symm
    simp only [permute_out k _ _ _ _ _ hc]
    exact hu.mask i j
  intro j
  exact hu.body j

theorem cost (c : Col) (π : Shuffle) (D : offer) {r : ℕ} (hd : Mixture S D r) :
    Mixture S (applyMap k (permute k c π) D) r := by
  let X := fun Y : O ↦ permute k c π (readRaw Y)
  let G := fun Y ↦ save (X Y)
  have he : pull G S = pull X (HelperEntropy.signals k) := by
    unfold StoredParity.Circuit.wires stored pull G HelperEntropy.signals
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  have hg : Builds S (pull G S) 0 := by
    rw [he]
    simpa using! bundle (wires k c π)
  obtain ⟨I,inst,μ,f,hp,h1,hf,ha⟩ := hd
  refine ⟨I,inst,μ,fun i ↦ f i ∘ G,hp,h1,?_,fun Y ↦ ha (G Y)⟩
  intro i
  have hr := (hf i).subst G
  rw [show pull G {f i} = {f i ∘ G} from Set.image_singleton] at hr
  simpa only [zero_add] using Builds.series hg hr

theorem permute_exchange (c : Col) (π : Shuffle) (i j : Pos)
    (hp : π (i,last k) = (j,last k)) :
    Exchange k i j c (permute k c π) :=
  ⟨⟨Function.LeftInverse.injective (permute_inverse k c π),
    Function.RightInverse.surjective (permute_inverse k c π.symm)⟩,
    fun D hd ↦ cost k c π D hd,permute_away k c π j,permute_send k c π i j hp⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.EntrySwap
