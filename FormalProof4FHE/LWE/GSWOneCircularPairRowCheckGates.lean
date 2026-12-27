import FormalProof4FHE.LWE.GSWOneCircularPairRowCheckRanks

/-! # Polynomial-size separation of the two rank criteria -/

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

/-! ## Comparing words read by Boolean circuits -/

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation (every)

variable {X : Type} {q w a b : ℕ} {U : Signals X}

theorem at_bit {f : X → ZMod q} (h : Has U w f a) (i : Fin w) :
    Builds U {fun x ↦ (word w (f x)).getLsbD i.val} a := by
  simpa only [add_zero] using Builds.series h
    (.wires (Set.singleton_subset_iff.mpr ⟨i,rfl⟩ :
      {fun x ↦ (word w (f x)).getLsbD i.val} ⊆
        Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires w f))

theorem eq_word [NeZero q] (hq : q = 2^w) {f g : X → ZMod q} (hf : Has U w f a) (hg : Has U w g b) :
    Builds U {fun x ↦ decide (f x = g x)} (w * (a+b+1+1)) := by
  let E := fun (i : Fin w) x ↦ (word w (f x)).getLsbD i.val = (word w (g x)).getLsbD i.val
  have he (x : X) : (∀ i, E i x) ↔ f x = g x := by
    refine ⟨fun h ↦ ?_,fun h i ↦ by simp [E,h]⟩
    have hw : word w (f x) = word w (g x) :=
      BitVec.eq_of_getLsbD_eq fun i hi ↦ h ⟨i,hi⟩
    have hv := congrArg BitVec.toNat hw
    apply ZMod.val_injective
    simpa only [word,BitVec.toNat_ofNat,← hq,Nat.mod_eq_of_lt (f x).val_lt,
      Nat.mod_eq_of_lt (g x).val_lt] using hv
  simpa only [he,Fintype.card_fin] using every E
    (fun i ↦ combine (at_bit hf i) (at_bit hg i) (fun v u ↦ decide (v = u)))

end

/-! ## A polynomial circuit bound for every choice of row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k

local notation "I" => Fin (dimension k)

local notation "View" => StoredParity.Circuit.View k
local notation "adv" => advantage (native k) N pub (fresh k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Validation (every)

local notation "M" => count k
local notation "b" => width k

noncomputable def price : Polynomial ℕ :=
  let w := (Polynomial.X + 1 : Polynomial ℕ)^2
  rowPolynomial * (w * (w*(4*w+2)+1+1)+1)

theorem price_eq :
    price.eval k = M * (b * (adder b + 1 + 1) + 1) := by
  simp only [price,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_ofNat,rowPolynomial_eval,Polynomial.eval_X,adder]
  rfl

theorem gates (p : I) : Builds S {check k p} (price.eval k) := by
  let E := fun (j : Fin M) (X : View) ↦ (raw k X).1 p j = (raw k X).2 j + (raw k X).2 j
  have hq : modulus k = 2^b := by unfold modulus; rfl
  have he (X : View) : (∀ j, E j X) ↔ (raw k X).1 p = (raw k X).2 + (raw k X).2 :=
    ⟨fun h ↦ funext h,fun h j ↦ congrFun h j⟩
  have hd : BatchSize S b (raw k) 0 := NativeHints.load_size k
  have hx := every E (fun j ↦ eq_word hq (hd.mask p j) (plus hq (hd.body j) (hd.body j)))
  simpa only [Fintype.card_fin,he,zero_add,price_eq] using! hx

theorem efficient (p : ZeroResponse.Pivot) : Small (fun i ↦ test i (p i)) price := by
  intro i
  exact ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ check i (p i),fun _ ↦ zero_le_one,by simp,
    fun _ ↦ gates i (p i),fun _ ↦ by simp [test]⟩

theorem separation (hk : 1 ≤ k) (p : I) :
    Builds S {check k p} (price.eval k) ∧ adv (test k p) = 0 ∧
      (Matrix.of (PairMarginal.means k (test k p) p)).rank = 1 ∧
      ¬ ∃ q, PairRank.OneRow k (test k p) q :=
  ⟨gates k p,perfect k p,averaged k p,fun h ↦ by
    obtain ⟨q,hq⟩ := h
    exact all k hk p q hq⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PairRowCheck
