import FormalProof4FHE.LWE.GSWOneCircularNativeCarryEquivalence

/-! # Simultaneous access to the gadget bit at every level -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCarry
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeXor (Layout Label pad record anchor parity code Fits val same)
open NativeHints (reference address relevant expose upperPart body observeBody penalty)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank levelRow Index)
open GSWQuadraticPreimageGSW

/-! ## A correction in the kernel of the relative words -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "stepSize" => (2:R)^cutoff k
local notation "anchorScale" => (2:R)^(width k - cutoff k)
variable {d : ℕ} (ι : Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))
local notation "Table" => Fin (dimension k) → Fin (dimension k) → ZMod (modulus k)

def Symmetric (E : Table) := ∀ i j, E i j = E j i

theorem on_reference (E : Table) (hs : Symmetric k E) (i j : Fin N)
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
    shift k T E (reference k i j) = -stepSize*(2*E i j) := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [reference,min_eq_left h.le,max_eq_right h.le,pair]
    exact ite_eq_left (show relevant k T (i,j,NativeHints.baseLevel k) from ⟨hi,hj,hne,le_rfl⟩)
  rw [reference,min_eq_right h.le,max_eq_left h.le,pair,hs i j]
  exact ite_eq_left (show relevant k T (j,i,NativeHints.baseLevel k) from ⟨hj,hi,hne.symm,le_rfl⟩)

theorem ratio (E : Table) (hs : Symmetric k E) (i j : Fin N) (ℓ : Fin Wg)
    (h : relevant k T (i,j,ℓ)) :
    shift k T E (levelRow k (i,j.succ) ℓ) =
      (2:R)^(ℓ.val-cutoff k)*shift k T E (reference k i j) := by
  rw [pair,ite_eq_left h,on_reference k T E hs i j h.1 h.2.1 h.2.2.1,
    ← mul_assoc ((2:R)^(ℓ.val-cutoff k)),mul_neg,← pow_add,Nat.sub_add_cancel h.2.2.2]

theorem scaled (E : Table) (c : Fin M) : anchorScale * shift k T E c = 0 := by
  unfold shift
  cases address k c with
  | none => exact mul_zero _
  | some a =>
    dsimp only
    by_cases h : relevant k T a
    · rw [ite_eq_left h,← mul_assoc,mul_neg,← pow_add,
        show width k - cutoff k + a.2.2.val =
          width k - cutoff k + cutoff k + (a.2.2.val-cutoff k) by
            have := h.2.2.2; omega,
        pow_add _ _ (a.2.2.val-cutoff k),pow_add,NativeHints.scale_zero,zero_mul,neg_zero,zero_mul]
    rw [ite_eq_right h,mul_zero]

theorem cancel (E : Table) (hs : Symmetric k E) : expose k T (shift k T E) = 0 := by
  funext c
  change _ = (0:R)
  refine each k (P := fun j ↦ expose k T (shift k T E) j = 0) ?_ ?_ c
  · intro i
    rw [NativeHints.expose_public,public_zero]
  rintro ⟨i,v⟩ ℓ
  cases v using Fin.cases with
  | zero => rw [NativeHints.expose_body,linear]
  | succ j =>
    by_cases h : relevant k T (i,j,ℓ)
    · unfold expose
      simp only [NativeHints.address_pair,ite_eq_left h]
      split
      · exact scaled k T E _
      rw [ratio k T E hs i j ℓ h,sub_self]
    rw [NativeHints.expose_other _ _ _ _ _ _ h,pair,ite_eq_right h]

end

/-! ## Keeping the message bit at every level along with the lower bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
variable {d : ℕ} (ι : Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))
local notation "Table" => Fin (dimension k) → Fin (dimension k) → ZMod (modulus k)

def through (b : Body) (i j : Fin N) (ℓ : Fin Wg) :=
  (b (levelRow k (i,j.succ) ℓ)).val % 2^(ℓ.val+1)

theorem low (ℓ : Fin Wg) (x y : R) :
    (x + -((2:R)^ℓ.val)*(2*y)).val % 2^(ℓ.val+1) = x.val % 2^(ℓ.val+1) := by
  let m := 2^(ℓ.val+1)
  have hm : m ∣ modulus k := by
    rw [show modulus k = 2^width k by unfold modulus; rfl]
    exact pow_dvd_pow 2 (show ℓ.val+1 ≤ width k from ℓ.isLt)
  let g : R →+* ZMod m := ZMod.castHom hm _
  have hg (z : R) : (g z).val = z.val % m := by
    rw [show g z = (z.val : ZMod m) by unfold g; rw [ZMod.castHom_apply,ZMod.cast_eq_val],
      ZMod.val_natCast]
  have h₀ : (2:ZMod m)^(ℓ.val+1) = 0 := by
    rw [show (2:ZMod m) = ↑(2:ℕ) by simp,← Nat.cast_pow]
    exact ZMod.natCast_self m
  rw [← hg,← hg,neg_mul,← mul_assoc,← pow_succ,map_add,map_neg,map_mul,map_pow,map_ofNat,
    h₀,zero_mul,neg_zero,add_zero]

theorem through_add (E : Table) (b : Body) : through k (b + shift k T E) = through k b := by
  funext i j ℓ
  unfold through
  erw [Pi.add_apply,pair]
  split
  · exact low k ℓ _ _
  rw [add_zero]

theorem top_eq (b : Body) (i j : Fin N) :
    through k b i j (NativeXor.top k) = (b (levelRow k (i,j.succ) (NativeXor.top k))).val := by
  have h : (NativeXor.top k).val+1 = width k :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by unfold width scale; positivity))
  rw [through,h,show 2^width k = modulus k by unfold modulus; rfl]
  exact Nat.mod_eq_of_lt (ZMod.val_lt _)

def Reads (f : ViewObserver k) :=
  ∀ (A : Mask) (u v : Body), expose k T u = expose k T v → through k u = through k v →
    f (save (A,u)) = f (save (A,v))

theorem unchanged (f : ViewObserver k) (hf : Reads k T f) (A : Mask) (b : Body)
    (E : Table) (hs : Symmetric k E) :
    f (save (A,b + shift k T E)) = f (save (A,b)) := by
  refine hf A _ _ ?_ (through_add k T E b)
  rw [NativeHints.expose_add,cancel k T E hs,add_zero]

end

/-! ## Security of all responses through their gadget bit -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
variable {d : ℕ} (ι : Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

open NativeShort (price)
open NativeHints (translated translate_body as_message)
open NativeDense (encode label_eq)

theorem invisible (f : ViewObserver k) (hf : Reads k T f) (s : Ks) (v : Body) :
    observeBody k f s (v + shift k T (turn ι s)) = observeBody k f s v := by
  rw [NativeHints.body_formula,NativeHints.body_formula]
  apply Finset.expect_congr rfl
  intro A _
  rw [NativeHints.trial,NativeHints.trial,PartialSearch.event,PartialSearch.event]
  apply congrArg (expectation _)
  funext e
  rw [← add_assoc,add_right_comm _ (shift k T (turn ι s))]
  simp only [unchanged k T f hf A _ _ (turn_symm ι s)]

theorem vanish (f : ViewObserver k) (hf : Reads k T f) : gap k ι T f = 0 := by
  simp [gap,invisible k ι T f hf]

theorem secure (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (h : ∀ᶠ i in atTop, ∃ (e : Place i) (U : Finset (Fin (dimension i))),
      (∀ p, e p ∈ U) ∧ Reads i U (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,hε,ht⟩ := negligible_distance hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add NativeHints.penalty_small hε)
  filter_upwards [h,ht] with i hi hu
  obtain ⟨e,U,hU,he⟩ := hi
  apply ENNReal.ofReal_le_ofReal
  have hz := (abs_le.mp (bound i e U (f i))).2
  rw [vanish i e U _ he,sub_zero] at hz
  exact hz.trans (add_le_add le_rfl (hu _ _ hU _ (hf i)))

theorem family (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P)
    (h : ∀ᶠ i in atTop, Reads i Finset.univ (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply secure hl P f hf
  filter_upwards [h] with i hi
  exact ⟨place i,Finset.univ,fun _ ↦ Finset.mem_univ _,hi⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCarry
