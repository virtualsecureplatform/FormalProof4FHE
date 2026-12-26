import FormalProof4FHE.LWE.GSWOneCircularEntrySwapRelocate

/-! # Equivalence between real-key pseudorandomness and one exchange -/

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
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Col" => Fin (count k)

local notation "Pos" => Fin (dimension k)
local notation "R" => ZMod (modulus k)

local notation "Vec" => Fin (dimension k) → ZMod (modulus k)
local notation "base" => (fun s : Bits (dimension k) ↦
  (binaryEmbed s : Fin (dimension k) → ZMod (modulus k)))

local notation "Label" => Bool × Bool
open Parity (flipBy)

def changes (i j : Pos) (b : Label) : Ks :=
  fun p ↦ if p = i then !b.1 else if p = j then b.2 else false

def displacement (i j : Pos) (b : Label) : Vec :=
  fun p ↦ if p = i then NativeXor.val b.1 - 1 else if p = j then NativeXor.val b.2 else 0

noncomputable def redo (i j : Pos) (b : Label) (D : offer) :=
  applyMap k (relocate k (displacement k i j b)) D

theorem label (i j : Pos) (hij : i ≠ j) (b : Label) (t : Ks) :
    On k i j (flipBy (changes k i j b) t) ↔ b = (t i,t j) := by
  rcases b with ⟨x,y⟩
  change On k i j (Parity.combine (changes k i j (x,y)) t) ↔ _
  cases x <;> cases y <;> cases hx : t i <;> cases hy : t j <;>
    simp [On,Parity.combine,changes,Ne.symm hij,hx,hy]

theorem relabel (i j : Pos) (t : Ks) :
    base t = base (flipBy (changes k i j (t i,t j)) t) + displacement k i j (t i,t j) := by
  funext p
  change (binaryEmbed t p : R) =
    binaryEmbed (Parity.combine (changes k i j (t i,t j)) t) p + _
  by_cases hp : p = i
  · subst p
    cases hx : t i <;> simp [binaryEmbed,Parity.combine,changes,displacement,NativeXor.val,hx]
  by_cases hj : p = j
  · subst p
    cases hx : t j <;> simp [binaryEmbed,Parity.combine,changes,displacement,NativeXor.val,hx,hp]
  simp [changes,Parity.combine,displacement,hp,hj,binaryEmbed]

theorem one_label (i j : Pos) (hij : i ≠ j) (b : Label) (c : Col) (D : offer) :
    pinned k i j c (redo k i j b D) =
      𝔼 t : Ks, if b = (t i,t j) then delta k t c D else 0 := by
  symm
  unfold pinned
  refine Fintype.expect_equiv (flipBy (changes k i j b)) _ _ fun t ↦ ?_
  rw [label k i j hij]
  split
  · rename_i he
    subst b
    exact (delta_adjusted k _ _ _ (relabel k i j t) D c).symm
  rfl

theorem total (i j : Pos) (hij : i ≠ j) (c : Col) (D : offer) :
    (∑ b : Label, pinned k i j c (redo k i j b D)) =
      NativeMirror.value k D (0,-top k c) - NativeMirror.value k D 0 := by
  simp_rw [one_label k i j hij]
  rw [← Finset.expect_sum_comm,NativeMirror.value_body,NativeMirror.value_zero,NativeClique.real_eq,
    NativeClique.outcome,NativeClique.outcome,← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl (fun t _ ↦ by simp [delta,sub_eq_add_neg])

theorem finite (i j : Pos) (hij : i ≠ j) (c : Col) (D : offer) :
    ∃ b, NativeMirror.dist k D (0,-top k c) ≤ 4*|pinned k i j c (redo k i j b D)| := by
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ
    (fun b ↦ |pinned k i j c (redo k i j b D)|) Finset.univ_nonempty
  refine ⟨b,?_⟩
  rw [NativeMirror.dist,← total k i j hij]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans_eq (by
    simp [Fintype.card_prod]))

end

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem random_of_stable (c : MapCol) (h : NativeMirror.Stable (fun k ↦ (0,top k (c k)))) :
    Pseudorandom := by
  let a := NativePublic.first
  have ht := NativeMirror.swap a c _ h
  simp_rw [NativeMirror.back] at ht
  have hf : NativeHalf.Secure a := by
    intro P D hd
    refine negligible_of_le ?_ (ht P D hd)
    intro k
    apply ENNReal.ofReal_le_ofReal
    rw [NativeMirror.dist,NativeMirror.value_zero,abs_sub_comm]
    exact le_rfl
  exact NativePublic.real_to_ideal a (NativeHalf.response_of_bit a hf)

theorem pseudorandom_iff {c : MapCol} {i j : MapPos}
    {τ : Maps} (hij : ∀ k, i k ≠ j k) (h : Good c i j τ) :
    Pseudorandom ↔ Secure τ := by
  refine ⟨fun hc ↦ from_random hc h,fun hh ↦ ?_⟩
  have hs : NativeMirror.Stable (fun k ↦ (0,-top k (c k))) := by
    intro P D hd
    choose b hb using fun k ↦ finite k (i k) (j k) (hij k) (c k) (D k)
    have ht := pinned_small h hh (budget P) (fun k ↦ redo k (i k) (j k) (b k) (D k))
      (fun k ↦ gates k P (D k) (hd k) _)
    refine negligible_of_le ?_ (scaled 4 ht)
    intro k
    apply ENNReal.ofReal_le_ofReal
    simpa only [Polynomial.eval_ofNat,Nat.cast_ofNat] using hb k
  apply random_of_stable c
  simpa only [Prod.neg_mk,neg_zero,neg_neg] using NativeMirror.stable_neg _ hs

theorem circular_iff (hl : Hard dimension) {c : MapCol} {i j : MapPos}
    {τ : Maps} (hij : ∀ k, i k ≠ j k) (h : Good c i j τ) :
    Circular ↔ Secure τ :=
  (circular_iff_oneWay hl).trans (pseudorandom_iff_oneWay.symm.trans (pseudorandom_iff hij h))

end FormalProof4FHE.LWE.GSWOneCircular.EntrySwap
