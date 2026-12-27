import FormalProof4FHE.LWE.GSWOneCircularPairBalanceSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeRadixFlood

/-! # A balanced stored test with full translation ranks -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairRowCheck
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open NativePublic (rowMask row_phase)
open PairMarginal (value)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativeRadix (coefficient onBit)

/-! ## A stored observer comparing a mask row with twice the full body -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)

local notation "View" => StoredParity.Circuit.View k
local notation "adv" => advantage (native k) N pub (fresh k)

def raw (X : View) : Obs := readView (native k) (maskingView (native k) X)

theorem saved (X : Obs) : raw k (save X) = X := readView_storeTranscript _ _

def check (p : I) (X : View) : Bool :=
  decide ((raw k X).1 p = (raw k X).2 + (raw k X).2)

def test (p : I) : offer := fun X ↦ pure (check k p X)

theorem score (p : I) (A : Mask) (b : Y) :
    Pr[= true | test k p (save (A,b))].toReal = if A p = b+b then 1 else 0 := by
  by_cases h : A p = b+b <;> simp [test,check,saved,h]

theorem singular {G : Type} [AddCommGroup G] (u v : G) :
    u - v = u + u ↔ u + v = 0 := by
  rw [sub_eq_add_neg,add_right_inj,eq_comm,← eq_neg_iff_add_eq_zero]

theorem entry (p : I) (X : Obs) (u v : Y) :
    value k (test k p) p X u v = if u+v = 0 then 1 else 0 := by
  simp only [value,PairMarginal.write,score]
  change (if (if p = p then u - v else X.1 p) = u + u then (1:ℝ) else 0) = _
  simp only [ite_true,singular]

theorem perfect (p : I) : adv (test k p) = 0 := by
  apply PairBalance.latin k _ p
  exact fun X ↦ ⟨fun y ↦ if y = 0 then 1 else 0,(· + ·),
    fun u ↦ (Equiv.addLeft u).bijective,fun v ↦ (Equiv.addRight v).bijective,entry k p X⟩

end

/-! ## The signal separates all rows of the translated table -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)

local notation "W" => TFHE.Gadget.Base.Parameters.levels (native k)

def low : Fin W := ⟨0,by change 0 < (k+1)^2; positivity⟩

theorem bit (s : Ks) (i : I) :
    (sig s (levelRow k (i,0) (low k))).val = onBit (s i) := by
  have hm : 1 < modulus k := by
    rw [show modulus k = 2^width k by unfold modulus; rfl]
    exact one_lt_pow₀ (by decide) (by unfold width scale; positivity)
  rw [NativeRadix.signal_word]
  simp [coefficient,low,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hm,onBit]

theorem injective : Function.Injective (sig : Ks → Y) := by
  intro s t h
  funext i
  have he := bit k s i
  rw [h,bit] at he
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht,onBit] at he ⊢

theorem full {X Z : Type} [Fintype X] [Fintype Z]
    (T : X → Z → ℝ) (u : X → Z) (h : ∀ s t, T s (u t) = if s = t then 1 else 0) :
    (Matrix.of T).rank = Fintype.card X := by
  have he : Matrix.of (fun s t ↦ T s (u t)) = (1 : Matrix X X ℝ) := by
    ext i j
    rw [Matrix.of_apply,h,Matrix.one_apply]
  have hr := NativeProtocol.pull_rank T id u
  simp only [id_eq,he,Matrix.rank_one] at hr
  exact le_antisymm (Matrix.rank_le_card_height _) hr

def witness (p : I) (t : Ks) : Obs := (rowMask p (sig t),0)

theorem row (p : I) (v : Y) : rowMask p v p = v := by
  funext j
  simp [NativePublic.rowMask]

end

/-! ## Both fixed-direction matrices have full row rank -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Cap" => OppositePlant.allowance k

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)

theorem shifted (p : I) (A : Mask) (w : Y) : (A + rowMask p w) p = A p + w := by
  change A p + rowMask p w p = _
  rw [row]

theorem one (p : I) :
    (Matrix.of (MaskTranslateRank.rowTest k (test k p) p)).rank = Fintype.card (Ks) := by
  apply full _ (witness k p)
  intro s t
  simp only [MaskTranslateRank.rowTest,ResponseEnergy.rate,witness,score,shifted,row,
    zero_add,← sub_eq_add_neg,sub_eq_zero,(injective k).eq_iff]
  simp [eq_comm]

theorem zero (p : I) :
    (Matrix.of (PairRank.both k (test k p) p)).rank = Fintype.card (Ks) := by
  apply full _ (witness k p)
  intro s t
  simp only [PairRank.both,PairTranslation.read,NativePublic.offset,witness,ite_true,
    Prod.mk_add_mk,score,shifted,row,zero_add,add_left_inj,(injective k).eq_iff]
  simp [eq_comm]

theorem excess (p : I) : ¬ PairRank.OneRow k (test k p) p := by
  unfold PairRank.OneRow
  rw [one,zero]
  have he : Fintype.card (Ks) = 2^N := by simp [Bits]
  rw [he]
  have h : 2^Cap ≤ 2^N := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hh : 0 < 2^N := by positivity
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.PairRowCheck
