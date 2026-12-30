import FormalProof4FHE.LWE.GSWOneCircularPrefixListsReindex

/-! # Adding a short label to the disclosed prefix -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PrefixLists
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)

open HintPrefix (portion)

/-! ## An arbitrary label of the entire hint, in addition to a prefix -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "Observe" => SquarePad.Input k → ProbComp Bool

variable {r u m : ℕ}

def Extra (hr : r ≤ d) (m : ℕ) (F : Observe) :=
  ∃ g : G → Fin m, ∀ y y', portion k hr y = portion k hr y' → g y = g y' →
    ∀ X : OneSquare.Input k, F (y,X) = F (y',X)

theorem same (hr : r ≤ d) (s : Ks) (h : G) :
    portion k hr (relabel k r s h) = portion k hr h :=
  HintPrefix.unchanged k _ s
    (HintPrefix.pulls _ _ (HintPrefix.invisible k hr s)) h

theorem covers (hr : r+u=d) (F : Observe) (he : Extra k (show r ≤ d by omega) m F) :
    Covers k hr m F := by
  classical
  obtain ⟨g,hg⟩ := he
  intro h b
  have hm : r ≤ d := by omega
  let P := fun j y ↦ portion k hm y = portion k hm h ∧ g y = j
  have hex (j : Fin m) : ∃ y, (∃ z, P j z) → P j y := by
    by_cases hp : ∃ z, P j z
    · obtain ⟨z,hz⟩ := hp
      exact ⟨z,fun _ ↦ hz⟩
    exact ⟨h,fun e ↦ (hp e).elim⟩
  choose l hl using hex
  refine ⟨l,fun x ↦ ?_⟩
  let y := relabel k r (key k hr b x) h
  have hy := same k hm (key k hr b x) h
  have ht := hl (g y) ⟨y,hy,rfl⟩
  exact ⟨g y,hg y (l (g y)) (hy.trans ht.1.symm) ht.2.symm⟩

end

/-! ## Security of polynomially many post-disclosure readers -/

section

variable {U r : ℕ → ℕ}

def Short (k r u m : ℕ) (F : SquarePad.Input k → ProbComp Bool) :=
  ∃ hr : r+u=aux k, Covers k hr m F

def Labeled (k r u m : ℕ) (F : SquarePad.Input k → ProbComp Bool) :=
  r + u = aux k ∧ ∃ hr : r ≤ aux k, Extra k hr m F

theorem secure (hl : OuterLWE.Secure FreeSet.index U)
    (P T : Polynomial ℕ) (F : SquarePad.Readers) (hf : SquarePad.Efficient P F)
    (hg : ∀ᶠ i in atTop, Short i (r i) (U i) (T.eval i) (F i)) : SquarePad.Near F := by
  obtain ⟨δ,_,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index U hl (budget P)
  have ht := scaled T hd
  have he := negligible_ofReal_add ProductBaseline.small ProductBaseline.small
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he ht)
  filter_upwards [OneSquare.large,hg] with i hi he
  obtain ⟨hr,hh⟩ := he
  exact ENNReal.ofReal_le_ofReal (finite i hi hr P _ (hf i) hh (hc i))

theorem labeled (hl : OuterLWE.Secure FreeSet.index U)
    (P T : Polynomial ℕ) (F : SquarePad.Readers) (hf : SquarePad.Efficient P F)
    (hg : ∀ᶠ i in atTop, Labeled i (r i) (U i) (T.eval i) (F i)) : SquarePad.Near F := by
  refine secure (r := r) hl P T F hf ?_
  filter_upwards [hg] with i hi
  obtain ⟨hr,_,he⟩ := hi
  exact ⟨hr,covers i hr _ he⟩

theorem compiled (hl : OuterLWE.Secure FreeSet.index U)
    (P T : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hg : ∀ᶠ i in atTop, Short i (r i) (U i) (T.eval i) (SquarePad.read i (F i))) :
    DigitSlice.Secure noise F := by
  have hd : ∀ᶠ i in atTop, U i ≤ aux i := by
    filter_upwards [hg] with i hi
    obtain ⟨hr,_⟩ := hi
    omega
  exact (SquarePad.compiled (BlockLWE.larger hl hd) P F hf).mpr
    (secure hl _ _ _ (PrefixPrivacy.size P F hf) hg)

end

end FormalProof4FHE.LWE.GSWOneCircular.PrefixLists
