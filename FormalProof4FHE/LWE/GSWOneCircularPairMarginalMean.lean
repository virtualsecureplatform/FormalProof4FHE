import FormalProof4FHE.LWE.GSWOneCircularPairBlendSecurity

/-! # Coordinates and conditional means at a prescribed row -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairMarginal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open NativePublic (rowMask row_phase)
open PairTranslation (Legal)
open PairBlend (shifted)

/-! ## Coordinates attached to a single mask row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)

/-- At row p use the two coordinates b and b − A_p, keeping every other row. -/
def write (p : I) (X : Obs) (u v : Y) : Obs :=
  (Matrix.of (fun i ↦ if i = p then u-v else X.1 i),u)

noncomputable def value (D : offer) (p : I) (X : Obs) (u v : Y) :=
  Pr[= true | D (save (write k p X u v))].toReal

def shift (p : I) (w : Y) (s : Ks) : Obs :=
  (rowMask p w,(if s p then w else 0) + sig s)

theorem legal (p : I) (w : Y) (s : Ks) : Legal k s (shift k p w s) := by
  simp only [Legal,shift,row_phase]

theorem mask_eq (p : I) (w : Y) (X : Obs) (u v : Y) (h : u-v = X.1 p+w) :
    (write k p X u v).1 = X.1 + rowMask p w := by
  ext i j
  by_cases he : i = p
  · subst i
    simp [write,h,NativePublic.rowMask]
  simp [write,he,NativePublic.rowMask,Pi.single_eq_of_ne]

theorem insert (p : I) (w : Y) (s : Ks) (X : Obs) :
    X + shift k p w s =
      write k p X (X.2+(if s p then w else 0)+sig s)
        (X.2-X.1 p+sig s-(if s p then 0 else w)) := by
  refine Prod.ext (mask_eq k p w X _ _ ?_).symm ?_
  · cases h : s p <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> abel
  simp only [Prod.snd_add,shift,write,add_assoc]

end

/-! ## The two conditional acceptance means -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "I" => Fin (dimension k)

noncomputable def first (D : offer) (p : I) (s : Ks) (X : Obs) :=
  𝔼 v, value k D p X (X.2 + sig s) v

noncomputable def second (D : offer) (p : I) (s : Ks) (X : Obs) :=
  𝔼 u, value k D p X u (X.2 - X.1 p + sig s)

noncomputable def means (D : offer) (p : I) (s : Ks) :=
  if s p then second k D p s else first k D p s

theorem uniform (D : offer) (p : I) (s : Ks) (X : Obs) :
    (𝔼 w, shifted k D (shift k p w) s X) = means k D p s X := by
  simp only [PairBlend.shifted,PairTranslation.read,PairMarginal.insert,means]
  cases h : s p
  · simp only [Bool.false_eq_true,ite_false,add_zero,first]
    exact Fintype.expect_equiv (Equiv.subLeft (X.2-X.1 p+sig s)) _ _ (fun _ ↦ rfl)
  simp only [ite_true,sub_zero,second]
  exact Fintype.expect_equiv
    ((Equiv.addLeft X.2).trans (Equiv.addRight (sig s))) _ _ (fun _ ↦ rfl)

theorem rank_le (D : offer) (p : I) :
    (Matrix.of (means k D p)).rank ≤
      (Matrix.of (second k D p)).rank + (Matrix.of (first k D p)).rank :=
  PairRank.select_rank (fun s : Ks ↦ s p) (second k D p) (first k D p)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairMarginal
