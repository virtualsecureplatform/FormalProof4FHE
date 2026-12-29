import FormalProof4FHE.LWE.GSWOneCircularReflectionSpectrumSecurity

/-! # Changing the selected factor of each quadratic term in the stored key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredStar
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open FreshSphere (flip)
open LabeledProjection (Simulates)
open NativeParity (offset offset_run)

open NativeXor (val)
open GSWBinaryRandomization (Monomial monomialValue)

/-! ## Replacing one chosen endpoint at each off-diagonal gadget position -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "gwt" => GSWMixedStoredView.weight (native k) (dimension k) (publicSamples k)
local notation "gshape" => shape (native k) (dimension k) (publicSamples k)
local notation "Layout" => Bits (count k)

def orient {n : ℕ} (p : Bool) (u : Monomial n) : Option (Fin n × Fin n) :=
  match u with
  | .quadratic i j => if i = j then none else some (if p then (i,j) else (j,i))
  | _ => none

def term (p : Bool) (u : Monomial N) (t s : Ks) : R :=
  match orient p u with
  | none => monomialValue u (binaryEmbed s)
  | some (i,j) => binaryEmbed t i * binaryEmbed s j

def product (a : Layout) (t s : Ks) : Y := fun c ↦
  gwt c * term k (a c) (gshape c) t s

theorem at_same (p : Bool) (u : Monomial N) (s : Ks) :
    term k p u s s = monomialValue u (binaryEmbed s) := by
  cases u with
  | zero | linear => rfl
  | quadratic i j =>
    by_cases he : i = j <;> cases p <;> simp [term,orient,he,monomialValue,mul_comm]

theorem genuine (a : Layout) (s : Ks) : product k a s s = sig s := by
  funext c
  rw [product,at_same]
  rfl

theorem fits_term (p : Bool) (u : Monomial N) (t : Ks) :
    NativeXor.Fits (fun _ : Ks ↦ True) (term k p u t) := by
  cases u with
  | zero => exact NativeXor.constant _
  | linear i => exact NativeXor.bit i
  | quadratic i j =>
    by_cases he : i = j
    · subst j
      refine NativeXor.Fits.congr (NativeXor.bit i) ?_
      intro s _
      cases hs : s i <;> simp [term,orient,monomialValue,binaryEmbed,val,hs]
    cases p
    · refine NativeXor.Fits.congr ((NativeXor.bit i).mul (binaryEmbed t j : R)) ?_
      intro s _
      simp [term,orient,he,val,binaryEmbed]
    refine NativeXor.Fits.congr ((NativeXor.bit j).mul (binaryEmbed t i : R)) ?_
    intro s _
    simp [term,orient,he,val,binaryEmbed]

theorem affine (a : Layout) (t : Ks) :
    ∃ Z : Obs, ∀ s, offset s Z = product k a t s := by
  choose B v he using fun c ↦ (fits_term k (a c) (gshape c) t).mul (gwt c)
  refine ⟨(-(Matrix.of fun i c ↦ B c i),v),fun s ↦ ?_⟩
  rw [offset,vecMul_neg,sub_neg_eq_add,add_comm]
  funext c
  exact (he c s trivial).symm

theorem no_product (a : Layout) (t s : Ks) {c : Col} (hc : orient (a c) (gshape c) = none) :
    product k a t s c = sig s c := by
  rw [← genuine k a s]
  simp only [product,term,hc]

theorem selected (a : Layout) (t s : Ks) {c : Col} {i j : I}
    (hc : orient (a c) (gshape c) = some (i,j)) :
    product k a t s c = gwt c * (binaryEmbed t i * binaryEmbed s j) := by
  simp [product,term,hc]

open GSWMixedRandomization (jointShape jointWeight)
open GSWBinaryRandomization (selfKeyShape selfKeyWeight)

theorem public_none (a : Layout) (i : Fin pub) :
    orient (a (publicColumn g (n := N) (p := pub) i))
      (gshape (publicColumn g (n := N) (p := pub) i)) = none := by
  simp [shape,jointShape,publicColumn,orient]

theorem linear_none (a : Layout) (i : I) (t : Level) :
    orient (a (levelRow k (i,0) t)) (gshape (levelRow k (i,0) t)) = none := by
  simp [shape,jointShape,selfKeyShape,levelRow,selfKeyPosition_selfKeyColumn,orient]

theorem diagonal_none (a : Layout) (i : I) (t : Level) :
    orient (a (levelRow k (i,i.succ) t)) (gshape (levelRow k (i,i.succ) t)) = none := by
  simp [shape,jointShape,selfKeyShape,levelRow,selfKeyPosition_selfKeyColumn,orient]

theorem endpoints (a : Layout) (t s : Ks) (i j : I) (l : Level) (h : i ≠ j) :
    product k a t s (levelRow k (i,j.succ) l) =
      -((2:R)^l.val) * (if a (levelRow k (i,j.succ) l)
        then binaryEmbed t i * binaryEmbed s j else binaryEmbed t j * binaryEmbed s i) := by
  unfold product
  have hu : gshape (levelRow k (i,j.succ) l) = .quadratic i j := by
    simp [shape,jointShape,selfKeyShape,levelRow,selfKeyPosition_selfKeyColumn]
  have hw : gwt (levelRow k (i,j.succ) l) = -((2:R)^l.val) := by
    simp [GSWMixedStoredView.weight,jointWeight,selfKeyWeight,levelRow,selfKeyPosition_selfKeyColumn]
    rfl
  rw [hu,hw]
  cases he : a (levelRow k (i,j.succ) l) <;> simp [term,orient,h]

end

/-! ## Affine translations on any large family of vertex sets inside a ball -/

section
open NativeShort (overlap)
open FreeSet (nearby_overlap move)
theorem label {n m d : ℕ} (t : Bits n) (C : Fin d → Bits n)
    {S : Finset (Finset (Fin n))} (hs : ∀ A ∈ S, A.card ≤ m) :
    ∃ (a : S → Fin d → Fin (2*m+1)) (v : (Fin d → Fin (2*m+1)) → Fin d → Fin (n+1)),
      ∀ x, BinaryAux.code C (flip t x.val) = v (a x) := by
  have h₁ (x : S) (j : Fin d) := (nearby_overlap t (C j) x.val).trans
    (Nat.add_le_add_left (hs x.val x.property) _)
  have h₂ (x : S) (j : Fin d) : overlap t (C j) ≤ overlap (flip t x.val) (C j) + m := by
    have hx := nearby_overlap (flip t x.val) (C j) x.val
    rw [show flip (flip t x.val) x.val = t from (move x.val).symm_apply_apply t] at hx
    exact hx.trans (Nat.add_le_add_left (hs _ x.property) _)
  refine ⟨fun x j ↦ ⟨overlap (flip t x.val) (C j) + m - overlap t (C j),by
    have := h₁ x j; omega⟩,fun z j ↦
      ⟨min n ((z j).val + overlap t (C j) - m),by omega⟩,?_⟩
  intro x
  funext j
  apply Fin.ext
  simp only [BinaryAux.code]
  have := h₂ x j
  have := BinaryAux.overlap_le (flip t x.val) (C j)
  omega

end

section
variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "fee" => IntervalFifteen.price k
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)
local notation "Layout" => Bits (count k)

def Plenty (T : Finset Rows) (h l : ℕ) :=
  (∀ A ∈ T, A.card ≤ h) ∧ l * (2*h+1)^d * 2^(2*w) ≤ T.card

variable {T : Finset (Finset (Fin (dimension k)))} [Nonempty T] {J : Type} [Fintype J]
  {h : ℕ} {ε : ℝ}

theorem energy (ht : Plenty k T h (Fintype.card J)) (t : Ks) (tag : T → J) :
    ProjectionTest.Energy k (fun A : T ↦ flip t A.val) tag d β := by
  intro C f hf
  obtain ⟨a,v,hv⟩ := label t C ht.1
  simp only [hv]
  refine LocalReserve.selection w (fun x ↦ (tag x,a x))
    (fun i x ↦ f i.1 (v i.2) (flip t x.val))
    (fun _ ↦ LocalReserve.unit _ (hf _ _) _ (FreeSet.injective t)) ?_
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using ht.2

noncomputable def gap (a : Layout) (s t : Ks) (z : Y) (D : offer) :=
  |IntervalDepth.observe k µ D s (product k a t s + z) - score fair D|

theorem point (ht : Plenty k T h (Fintype.card J)) (t : Ks)
    (tag : T → J) (a : J → Layout) (z : J → Y) (F : J → offer)
    (hc : ∀ j, Simulates k (F j) ε) :
    (𝔼 A : T, gap k (a (tag A)) (flip t A.val) t (z (tag A)) (F (tag A))) ≤ fee ε := by
  choose Z he using fun j ↦ affine k (a j) t
  have H := LabeledProjection.translated_bound k _ _ (energy k ht t tag) F hc
    (fun j ↦ Z j + (0,z j))
  refine le_trans (le_of_eq ?_) H
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  have hp (s : Ks) (j : J) : offset s (Z j + (0,z j)) = product k (a j) t s + z j := by
    rw [← he]
    simp [offset,sub_add_eq_add_sub]
  rw [gap,OuterLWE.value,offset_run,hp]
  rfl

theorem average (ht : Plenty k T h (Fintype.card J))
    (tag : Ks → Rows → J) (a : Ks → J → Layout) (z : Ks → J → Y) (F : Ks → J → offer)
    (hc : ∀ t j, Simulates k (F t j) ε) :
    (𝔼 A : T, 𝔼 s, gap k (a (FreshSphere.flip s A.val) (tag s A.val)) s (FreshSphere.flip s A.val)
      (z (FreshSphere.flip s A.val) (tag s A.val))
      (F (FreshSphere.flip s A.val) (tag s A.val))) ≤ fee ε := by
  have hx (t : Ks) := point k ht t (fun A ↦ tag (flip t A.val) A.val)
    (a t) (z t) (F t) (hc t)
  have hu := Finset.expect_le (s := Finset.univ) Finset.univ_nonempty
    (fun t _ ↦ hx t)
  rw [Finset.expect_comm] at hu
  refine le_trans (le_of_eq ?_) hu
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  symm
  refine Fintype.expect_equiv (FreeSet.move A.val) _ _ fun t ↦ ?_
  have he : flip (FreeSet.move A.val t) A.val = t := (FreeSet.move A.val).symm_apply_apply t
  rw [he]
  rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredStar
