import FormalProof4FHE.LWE.GSWOneCircularMaskAgreement

/-! # Exact phase agreement on the original GSW columns -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Agreement
open Restriction Prediction GSWSelfKey GSWSampling Tangent.Clique GSWQuadraticPreimageGSW

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (E : Model g p d n) (b : Bits (n-d))
local notation "M" => errorCount g n p

theorem column (hg : 0 < g.levels) (x : Fin n → ZMod q) (i j : Fin n) (h : i ≠ j) :
    Layout.cross g n p x (Fin.natAdd p (selfKeyColumn i j.succ ⟨0,hg⟩)) =
      -(x i * x j) := by
  simp [Layout.cross, quadratic, fullLayout, selfKeyLayout, encryptedIndex,
    h.symm, TFHE.Gadget.Base.gadget, dotProduct, mulVec, mul_ite]

theorem linear (S : Finset (Bits d)) (L : Masks q n M) (c : Fin M) :
    (fun a : S ↦ vecMul (binaryEmbed (join E.layout Bool (a.val,b))) L c) ∈ forms S q := by
  have h (i : Fin n) :
      (fun a : S ↦ (binaryEmbed (join E.layout Bool (a.val,b)) i : ZMod q)) ∈ forms S q := by
    obtain ⟨x,rfl⟩ := E.layout.surjective i
    cases x with
    | inl i =>
      convert basic (q := q) S (some i) using 1
      funext a
      simp [basis, binaryEmbed, join]
    | inr j =>
      convert Submodule.smul_mem (forms S q) (binaryEmbed b j : ZMod q) (unit S) using 1
      funext a
      simp [binaryEmbed, join]
  have he := Submodule.sum_mem (forms S q) (t := Finset.univ)
    (fun i _ ↦ Submodule.smul_mem (forms S q) (L i c) (h i))
  convert he using 1
  funext a
  simp [Finset.sum_apply, vecMul, dotProduct, mul_comm]

def agrees (a : Bits d) : Prop :=
  let s := join E.layout Bool (a,b)
  phase g p E s = Direct.signal g p s ∅

theorem all_products (hg : 0 < g.levels) (S : Finset (Bits d))
    (hs : ∀ a ∈ S, agrees g p E b a) : complete S q := by
  intro i j hij
  let u := E.layout (.inl i)
  let v := E.layout (.inl j)
  let c : Fin M := Fin.natAdd p (selfKeyColumn u v.succ ⟨0,hg⟩)
  have hu : u ≠ v := by simp [u,v,hij]
  have h := Submodule.sub_mem (forms S q) (linear g p E b S (Layout.affine g n p) c)
    (Submodule.add_mem (forms S q) (linear g p E b S (E.slope b) c)
      (Submodule.smul_mem (forms S q) (E.offset b c) (unit S)))
  convert h using 1
  funext a
  let s := join E.layout Bool (a.val,b)
  have he := hs a.val a.property
  change phase g p E s = Direct.signal g p s ∅ at he
  have hz := Shear.quadratic g p s
  unfold Shear.missing at hz
  rw [← he] at hz
  have hc := congrFun hz c
  change vecMul (binaryEmbed s) (E.slope ((join E.layout Bool).symm s).2) c +
    E.offset ((join E.layout Bool).symm s).2 c - vecMul (binaryEmbed s) (Layout.affine g n p) c =
    Layout.cross g n p (binaryEmbed s) c at hc
  have hm : Layout.cross g n p (binaryEmbed s) c = -(binaryEmbed s u * binaryEmbed s v) :=
    column g p hg (binaryEmbed s) u v hu
  rw [hm] at hc
  have h1 : (binaryEmbed s u : ZMod q) = basis S (some i) a := by
    simp [s,u,basis,binaryEmbed,join]
  have h2 : (binaryEmbed s v : ZMod q) = basis S (some j) a := by
    simp [s,v,basis,binaryEmbed,join]
  rw [h1,h2, show ((join E.layout Bool).symm s).2 = b by simp [s]] at hc
  change basis S (some i) a * basis S (some j) a =
    vecMul (binaryEmbed s) (Layout.affine g n p) c -
      (vecMul (binaryEmbed s) (E.slope b) c + E.offset b c * 1)
  rw [mul_one]
  rw [← neg_neg (basis S (some i) a * basis S (some j) a), ← hc, neg_sub]

theorem bound (hq : 1 < q) (hg : 0 < g.levels) (S : Finset (Bits d))
    (hs : ∀ a ∈ S, agrees g p E b a) : S.card ≤ d+1 :=
  limit S hq (all_products g p E b hg S hs)

open Classical
noncomputable def hits := Finset.univ.filter (agrees g p E b)

theorem hits_le (hq : 1 < q) (hg : 0 < g.levels) :
    (hits g p E b).card ≤ d+1 :=
  bound g p E b hq hg _ (fun _ h ↦ (Finset.mem_filter.mp h).2)

theorem tangent_hits (hq : 1 < q) (hg : 0 < g.levels)
    (e : Block.Pool.LayoutAt d n) (u : Bits d) :
    (hits g p (Guess.model g p e u) b).card = d+1 := by
  refine le_antisymm (hits_le g p _ b hq hg) ?_
  have h : (Corner.small d).image (guessAt u) ⊆ hits g p (Guess.model g p e u) b := by
    intro a ha
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    let s := join e Bool (guessAt u T,b)
    change phase g p (Guess.model g p e u) s = Direct.signal g p s ∅
    have hh := Guess.match_phase g p e s T
    have hu : guessAt ((join e Bool).symm s).1 T = u := by
      simp only [s, Equiv.symm_apply_apply]
      funext i
      by_cases hi : i ∈ T <;> simp [guessAt, Parity.flipBy, Parity.combine, hi]
    rw [hu] at hh
    rw [hh]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((Corner.small_iff _).mp hT) with hz | ho
    · rw [Finset.card_eq_zero.mp hz, ← Guess.match_phase]
      have he (x : Bits d) : guessAt x ∅ = x := by
        funext i
        simp [guessAt, Parity.flipBy, Parity.combine]
      rw [he, Guess.Spectrum.hit]
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ho
    rw [hi, Guess.Spectrum.singleton]
  simpa only [Finset.card_image_of_injective _ (guessAt u).injective, Corner.small_card]
    using Finset.card_le_card h

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Agreement
