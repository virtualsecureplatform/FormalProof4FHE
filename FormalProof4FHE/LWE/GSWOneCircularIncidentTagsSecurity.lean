import FormalProof4FHE.LWE.GSWOneCircularProjectedTagsSecurity

/-! # All incident columns and dense subset sums of the full quadratic table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IncidentTags
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux rounds)
open IntervalTriangle (Table signals)

open FirstSample (gap)
open TableParity (Tags)

open FixedBlock (clear)

open Sketch (accept)

open PrecisionBudget (span)

open ExactFamily (limit)

open LabelledHash (Coins)

open SampleHash (body)
open ExtraSample (inputs)

open ExtraCircuit (joint cost)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open ExtraCircuit (known reference)

open ProjectedTags (Covered phase)
open FixedBlock (ordinary)
open ResponsePad (height)

/-! ## Using one label for every term incident to a chosen set -/

section

variable (k : ℕ)
local notation "j₀" => FreeSet.index k
local notation "w" => width (FreeSet.index k)
local notation "V" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Z" => IntervalOrdinary.correction k
local notation "H" => ResponsePad.height k

variable (U : Finset (Fin (aux k)))
local notation "ticket" => (U → Bool)
local notation "residual" s:arg => IntervalOrdinary.correction k (clear U s)
local notation "attenuate" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k)/3)

def restriction (s : Ks) : ticket := fun i ↦ s i.val

theorem linear (t : ticket) (c : Col) :
    ∃ v : V, ∀ s : Ks, restriction k U s = t → Z s c = (residual s) c - binaryEmbed s ⬝ᵥ v := by
  obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers c
  by_cases hx : x ∈ U
  · refine ⟨Pi.single y (H * if t ⟨x,hx⟩ then 1 else 0),fun s e ↦ ?_⟩
    rw [FixedBlock.clean k U s _ ((FixedBlock.incident U hxy).mpr (Or.inl hx)),
      dotProduct_single,IntervalOrdinary.entry,← e]
    cases ex : s x <;> cases ey : s y <;> simp [binaryEmbed,height,restriction,ex,ey]
  by_cases hy : y ∈ U
  · refine ⟨Pi.single x (H * if t ⟨y,hy⟩ then 1 else 0),fun s e ↦ ?_⟩
    rw [FixedBlock.clean k U s _ ((FixedBlock.incident U hxy).mpr (Or.inr hy)),
      dotProduct_single,IntervalOrdinary.entry,← e]
    cases ex : s x <;> cases ey : s y <;> simp [binaryEmbed,height,restriction,ex,ey]
  refine ⟨0,fun s _ ↦ ?_⟩
  simp [IntervalOrdinary.entry,binaryEmbed,clear,hx,hy]

theorem translation (t : ticket) :
    ∃ A : As, ∀ s : Ks, restriction k U s = t → Z s = phase s (A,residual s) := by
  choose v hv using linear k U t
  refine ⟨Matrix.of fun i j ↦ v j i,fun s hs ↦ funext fun c ↦ ?_⟩
  exact hv c s hs

theorem vanishes : attenuate * H = 0 := by
  unfold height
  rw [← pow_add,Nat.add_sub_of_le (Nat.div_le_self _ _),← Nat.cast_ofNat,← Nat.cast_pow,
    show 2^w = modulus j₀ by unfold modulus; rfl,ZMod.natCast_self]

theorem low (s : Ks) (c : Col) : attenuate * Z s c = 0 := by
  obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers c
  rw [IntervalOrdinary.entry,mul_neg,← mul_assoc,← mul_assoc]
  change -(attenuate * H * _ * _) = 0
  rw [vanishes,zero_mul,zero_mul,neg_zero]

end

/-! ## Charging only the visible sums of the remaining products -/

section

variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "V" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "Joint" => Table k × Table k → ProbComp Bool
local notation "Ks" => Bits (aux k)
local notation "Z" => IntervalOrdinary.correction k

variable (U : Finset (Fin (aux k)))
local notation "ticket" => (U → Bool)
local notation "residual" s:arg => IntervalOrdinary.correction k (clear U s)
local notation "attenuate" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k)/3)
local notation "Words" => Coins (Nat.choose (aux k) 2) 1

def Resolves {L : Type} (g : Ks → L) (D : Joint) := ∀ s t, g s = g t →
  ∀ (A : As) (f : Ys) (V' : Tr),
    accept (D ((A,f + residual s),V')) = accept (D ((A,f + residual t),V'))

theorem covered {L : Type} [Fintype L] {g : Ks → L} {D : Joint} (hg : Resolves k U g D)
    {b : ℕ} (hb : 2^U.card * Fintype.card L ≤ b) : Covered Z D b := by
  choose A hA using translation k U
  let Y : ticket × L → Tr := fun e ↦ (A e.1,residual (Function.invFun g e.2))
  have hc : Fintype.card (ticket × L) ≤ b := by
    simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using hb
  refine ⟨ticket × L,inferInstance,hc,Y,fun s ↦ ⟨(restriction k U s,g s),?_⟩⟩
  intro X V'
  have ht : g s = g (Function.invFun g (g s)) := (Function.invFun_eq ⟨s,rfl⟩).symm
  have e := hg s _ ht X.1 (X.2 - binaryEmbed s ᵥ* A (restriction k U s)) V'
  rw [hA (restriction k U s) s rfl]
  cases X
  simp only [Y,ProjectedTags.phase,Prod.mk_add_mk,add_zero]
  simpa only [sub_add_eq_add_sub,add_sub_assoc] using e

def Reads {r : ℕ} (x : Fin r → Words) (D : Joint) :=
  ∀ (A : As) (f g : Ys), (∀ c ∈ ordinary U, f c = g c) →
    (∀ c, attenuate * f c = attenuate * g c) →
    (∀ l, body f (x l) = body g (x l)) →
    ∀ V' : Tr, accept (D ((A,f),V')) = accept (D ((A,g),V'))

theorem codes {r : ℕ} (x : Fin r → Words) :
    ∃ g : Ks → Fin r → Fin (n+1),
      ∀ s t, g s = g t → ∀ l, body (residual s) (x l) = body (residual t) (x l) := by
  choose v hv using fun l ↦ ExtraPrivacy.quadratic k (x l)
  choose j hj using hv
  refine ⟨fun s l ↦ j l (clear U s),fun s t e l ↦ ?_⟩
  simp only [hj,show j l (clear U s) = j l (clear U t) from congrFun e l]

theorem entries {r : ℕ} {x : Fin r → Words} {D : Joint} (hr : Reads k U x D)
    {b : ℕ} (hb : 2^U.card * (n+1)^r ≤ b) : Covered Z D b := by
  obtain ⟨g,hg⟩ := codes k U x
  have hc : 2^U.card * Fintype.card (Fin r → Fin (n+1)) ≤ b := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using hb
  refine covered k U (g := g) ?_ hc
  intro s t e A f V'
  refine hr A _ _ ?_ ?_ ?_ V'
  · intro c h
    rw [Pi.add_apply,Pi.add_apply,FixedBlock.clean k U _ c h,FixedBlock.clean k U _ c h]
  · intro c
    simp only [Pi.add_apply,mul_add,low]
  intro l
  simp only [body,add_dotProduct]
  exact congrArg (_ + ·) (hg s t e l)

end

/-! ## A growing number of projections of all quadratic responses -/

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "sig" i:arg => inputs (FreeSet.index i) (aux i) (Nat.choose (aux i) 2)
local notation "Joint" i:arg => (Table i × Table i) → ProbComp Bool
local notation "prodTags" => IntervalOrdinary.correction
local notation "Words" i:arg => Coins (Nat.choose (aux i) 2) 1
local notation "Block" i:arg => Finset (Fin (aux i))
local notation "Z" i:arg => IntervalOrdinary.correction i
local notation "raw" i:arg => ((0:Tags) i)

def Visible (i a b : ℕ) (D : Joint i) :=
  ∃ U : Block i, U.card ≤ a * span i ∧ ∃ r ≤ limit b i, ∃ x : Fin r → Words i, Reads i U x D

theorem cost {i a b : ℕ} (hr : 1 ≤ rounds i) {D : Joint i} (hd : Visible i a b D) :
    Covered (Z i) D (((Polynomial.X+1:Polynomial ℕ)^(a+2*b)).eval i) := by
  obtain ⟨U,hu,r,ht,x,hx⟩ := hd
  refine entries i U hx ?_
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,pow_add]
  apply Nat.mul_le_mul
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hu
    rw [Nat.mul_comm a, pow_mul] at hh
    exact hh.trans (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)) _)
  exact (Nat.pow_le_pow_right (by omega) ht).trans (ErrorHints.paths b i hr)

noncomputable def gap (i : ℕ) (c : Cols i) (D : Joint i) :=
  𝔼 s, |known (χ i) (Z i) c s D - known (χ i) (raw i) c s D|

theorem compare (i : ℕ) (c : Cols i) (D : Joint i) :
    gap i c D ≤ joint (χ i) (Z i) c D + joint (χ i) (raw i) c D := by
  unfold gap joint
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [abs_sub_comm (known _ (raw i) _ _ _) (reference c D)]
  exact abs_sub_le _ _ _

theorem signed (i : ℕ) (c : Cols i) (D : Joint i) :
    |accept (ExtraSample.addSample (χ i) (Z i) c true D) -
      accept (ExtraSample.addSample (χ i) (raw i) c true D)| ≤ gap i c D := by
  rw [ExtraCircuit.genuine,ExtraCircuit.genuine,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

theorem secure (hl : regular) (P : Polynomial ℕ) (a b : ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ (c : Cols i) (D : Joint i),
        Mixture (sig i) D (P.eval i) → Visible i a b D →
          gap i c D ≤ δ i ∧ ExtraSample.gap (χ i) (Z i) c D ≤ δ i := by
  obtain ⟨δ,hd,hp⟩ := ProjectedTags.secure hl prodTags ((Polynomial.X+1)^(a+2*b)) P
  obtain ⟨ε,he,hs⟩ := ExtraPrivacy.ordinary hl P
  refine ⟨_,negligible_ofReal_add hd he,?_⟩
  filter_upwards [hp,hs,FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hu hr
  refine ⟨add_nonneg hi.1 hu.1,fun c D hf hv ↦ ?_⟩
  have ht := hi.2 c D hf (cost hr hv)
  exact ⟨(compare i c D).trans (add_le_add ht.2 (hu.2 c D hf).2),
    (ExtraCircuit.control _ _ c D).trans (ht.1.trans (le_add_of_nonneg_right hu.1))⟩

theorem projected (hl : regular) (P : Polynomial ℕ) (F : ∀ i, Table i → ProbComp Bool)
    (hf : ∀ i, Mixture (signals i) (F i) (P.eval i)) (a b : ℕ)
    (hv : ∀ᶠ i in atTop, Visible i a b (ExtraPrivacy.ignore (F i))) :
    negligible (fun i ↦ ENNReal.ofReal (IntervalTriangle.difference i (F i))) := by
  obtain ⟨δ,hd,ht⟩ := ProjectedTags.table hl prodTags P ((Polynomial.X+1)^(a+2*b))
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [ht,hv,FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi hx hr
  exact ENNReal.ofReal_le_ofReal
    ((TableMoment.marginal _ _ _).trans (hi.2 _ (hf i) (cost hr hx)))

theorem stored (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) (a b : ℕ)
    (hv : ∀ᶠ i in atTop, Visible i a b
      (ExtraPrivacy.ignore (IntervalTriangle.observer i (F i)))) :
    DigitSlice.Secure IntervalCover.noise F :=
  (IntervalTriangle.comparison hl P F hf).mpr
    (projected hl (NativeTriangle.budget P) (fun i ↦ IntervalTriangle.observer i (F i))
      (fun i ↦ IntervalTriangle.efficient i P _ (hf i)) a b hv)

end

end FormalProof4FHE.LWE.GSWOneCircular.IncidentTags
