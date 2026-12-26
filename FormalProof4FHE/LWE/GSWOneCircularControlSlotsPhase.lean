import FormalProof4FHE.LWE.GSWOneCircularControlSlotsChoice

/-! # An affine signal by reordering only cross-pair gadget slots -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ControlSlots
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run permute)
open SecretCube (Ready rotated move move_at move_out)
open NativeParity (accept)
open WordSwap (unequal)
open Tangent.Clique.Direct

/-! ## Rewiring only the cross-pair targets of the selected controls -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "M" => count k
local notation "pub" => publicSamples k
local notation "Perm" => Equiv.Perm (Fin (dimension k))
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)

variable (L : Fin l × Bool ↪ Fin (dimension k)) (x : Bits l)

noncomputable def send : Fin (pub + N*((N+1)*Wg)) → Fin (pub + N*((N+1)*Wg)) :=
  Fin.addCases (fun j ↦ row j) (fun t ↦
    let a := selfKeyPosition N Wg t
    levelRow k (exchange L (flags L x a.2.1) a.1,a.2.1) a.2.2)

theorem send_public (i : Fin pub) : send k L x (row i) = row i := by
  simp [send,publicColumn]

theorem send_level (i : Index k) (d : Fin Wg) :
    send k L x (levelRow k i d) =
      levelRow k (exchange L (flags L x i.2) i.1,i.2) d := by
  unfold send levelRow
  erw [Fin.addCases_right]
  simp only [selfKeyPosition_selfKeyColumn]

theorem undo : Function.Involutive (send k L x) := by
  intro j
  apply NativeOracle.columns k _ _ _ j
  · intro i
    rw [send_public,send_public]
  intro i d
  simp only [send_level,exchange_twice L _ i.1]

noncomputable def slot : Equiv.Perm (Fin M) := (undo k L x).toPerm _

theorem slot_public (i : Fin pub) : slot k L x (row i) = row i := send_public k L x i

theorem level (i : Index k) (d : Fin Wg) :
    slot k L x (levelRow k i d) =
      levelRow k (exchange L (flags L x i.2) i.1,i.2) d := send_level k L x i d

theorem owner_out (i : Index k) (d : Fin Wg) (hi : i.1 ∉ Set.range L) :
    slot k L x (levelRow k i d) = levelRow k i d := by
  rw [level,exchange_out _ _ _ hi]

theorem target_out (i : Index k) (d : Fin Wg) (hi : ∀ a, i.2 ≠ (L a).succ) :
    slot k L x (levelRow k i d) = levelRow k i d := by
  rw [level,flags_out L x _ hi,exchange_none]

theorem crossing (i j : Fin l) (b c : Bool) (d : Fin Wg) :
    slot k L x (levelRow k (L (i,b),(L (j,c)).succ) d) =
      levelRow k (L (i,b ^^ (if i = j then false else x i)),(L (j,c)).succ) d := by
  rw [level,exchange_at,flags_at]

end

/-! ## The complete gadget phase after the exchanges -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index levelRow signal_product at_level at_public product)
variable (k : ℕ) {b l u : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "q" => modulus k
local notation "pub" => publicSamples k
local notation "Body" => Affine.Body k
local notation "Q" => StoredParity.signal (native k) pub
local notation "Pool" => Fin l × Bool ↪ Fin (dimension k)
local notation "Which" => Fin u ↪ Fin l
local notation "Tickets" => Bits u

theorem steady (L : Pool) (s : Ks) (x : Bits l) (v : Fin (N+1))
    (hv : ∀ a, v ≠ (L a).succ) :
    Fin.cases (motive := fun _ ↦ Bool) true (s ∘ exchange L x) v =
      Fin.cases (motive := fun _ ↦ Bool) true s v := by
  cases v using Fin.cases
  · rfl
  next t =>
    have ht : t ∉ Set.range L := by
      rintro ⟨a,rfl⟩
      exact hv a rfl
    simp [exchange_out _ _ _ ht]

theorem one_factor (L : Pool) (s : Ks) (i : Index k) :
    Single (fun x ↦ Worst.PublicRelation.Lifted.factor k
      (exchange L (flags L x i.2) i.1,i.2) (s ∘ exchange L x)) := by
  obtain ⟨t,v⟩ := i
  by_cases hv : ∀ a, v ≠ (L a).succ
  · simp only [Worst.PublicRelation.Lifted.factor,flags_out L _ v hv,exchange_none,steady k L s _ v hv]
    exact (oneBit L t).map (fun a ↦ s a && Fin.cases (motive := fun _ ↦ Bool) true s v)
  push Not at hv
  obtain ⟨⟨j,b⟩,rfl⟩ := hv
  refine Or.inr ⟨j,fun x y h ↦ ?_⟩
  simp only [Worst.PublicRelation.Lifted.factor,Function.comp_apply,Fin.cases_succ,localized L x y j b h t,
    exchange_at,h]

noncomputable def phase (L : Pool) (s : Ks) (x : Bits l) : Body :=
  fun j ↦ Q (s ∘ exchange L x) (slot k L x j)

theorem one_phase (L : Pool) (s : Ks) (j : Fin M) :
    Single (fun x ↦ phase k L s x j) := by
  apply NativeOracle.columns k _ _ _ j
  · intro i
    left
    intro x y
    simp only [phase,slot_public,← signal_product,at_public]
  intro i d
  simp only [phase,level,← signal_product,at_level,product]
  exact (one_factor k L s i).map (fun a ↦
    (if i.2 = 0 then (2 : ZMod q)^d.val else -((2 : ZMod q)^d.val)) * (if a then 1 else 0))

theorem chart (L : Pool) (s : Ks) (a : Which) (h : Ready (board L a) s) :
    ∃ C : SecretCube.Chart N M u q,
      C.key = rotated (board L a) s ∧ C.shift = fun x ↦ phase k L s (embed a x) := by
  obtain ⟨C,hc,hv⟩ := SecretCube.chart (board L a) s h (0:Body)
  let f : Tickets → Body := fun x ↦ phase k L s (embed a x)
  refine ⟨{ C with
    shift := f
    center := fun A ↦ C.center A + f (fun _ ↦ false)
    translate := fun A ↦ C.translate A + slopes f
    law := ?_ },hc,rfl⟩
  intro A x
  have he := C.law A x
  rw [hv,add_zero] at he
  have hp : ∀ j, Single (fun x ↦ f x j) := fun j ↦ (one_phase k L s j).embed_at a
  rw [he,affine f hp x,vecMul_add]
  abel

end

end FormalProof4FHE.LWE.GSWOneCircular.ControlSlots
