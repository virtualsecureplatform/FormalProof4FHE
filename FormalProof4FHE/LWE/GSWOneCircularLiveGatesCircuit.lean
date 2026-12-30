import FormalProof4FHE.LWE.GSWOneCircularLiftAccessCircuit

/-! # A size-preserving LWE circuit for all selected columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LiveGates
open scoped FormalProof4FHE
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView
open GSWAccumulator GSWMasking
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Restriction (Masks)
open PublicChallenge (levels)
open ShiftWords (outputs Sparse)
open LiftGates (showPair)
open ColumnInsert (fill)
open SparseShift (keyOffset keyFields cipherFields)
open LiftAccess (tag)
open LiveColumns (live ones)
open FixedInputs (Saves)

section

variable (k : ℕ)
local notation "W" => width k
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
variable (χ : ProbComp (ZMod (modulus k)))
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)

variable {u v r d l w : ℕ} [NeZero u] [NeZero v]

variable {t : ℕ}
local notation "Mask" => Fin (M+C) → Fin d → ZMod v
local notation "Signal" => Input → Bool
local notation "Reads" => Finset ((Input) → Bool)
local notation "SetCol" => Finset (Fin (M+C))
local notation "Short" => batch v d t w

variable (hu : u = 2^l) (hv : v = 2^w) (hq : modulus k = u*v) (hw : width k = l+w)
  (e : Fin d ⊕ Fin (dimension k-d) ≃ Fin (dimension k)) (x : Bits (dimension k-d))
  (B : Masks v (dimension k-d) (count k + (dimension k+1) * levels k))
  (z : HelperEntropy.Observation k)
  (Z : FreshLift.Coins u (dimension k) (count k) ((dimension k+1) * levels k)
    r (Fin (publicSamples k) → Bool))

include hu hv hq hw

theorem prepare (hz : Sparse (keyOffset k z)) (H : SetCol)
    (p : ↥H ↪ Fin t) (U : Mask) :
    Builds Short (pull (showPair k e x B z Z ∘ fill p U) (PublicChallenge.inputs k))
      (H.card * (8*w)) := by
  have hk : Builds Short (pull (fill p U) (outputs W (keyFields k e x B z Z)))
      (∑ h : Fin M, if Fin.castAdd C h ∈ H then 2*w+2*w else 0) :=
    ColumnCost.table hu hv hq hw p U _ _ _ _ _ _ _ hz
  have hc (bit : Bool) :
      Builds Short (pull (fill p U) (outputs W (cipherFields k e x B Z bit)))
        (∑ h : Fin C, if Fin.natAdd M h ∈ H then 2*w+2*w else 0) :=
    ColumnCost.table hu hv hq hw p U _ _ _ _ _ _ _ (SparseShift.cipher k bit)
  refine ((hk.parallel ((hc false).parallel (hc true))).budget (ColumnCost.total H w)).series
    (.wires ?_)
  rintro _ ⟨f,hf,rfl⟩
  rcases hf with ⟨a,ha,rfl⟩ | ⟨⟨bit,i,j⟩,h,rfl⟩
  · exact Or.inl ⟨_,SparseShift.key_wire k e x B z Z a ha,rfl⟩
  have hh := SparseShift.cipher_wire k e x B z Z bit i j h
  cases bit
  · exact Or.inr (Or.inl ⟨_,hh,rfl⟩)
  · exact Or.inr (Or.inr ⟨_,hh,rfl⟩)

/-- The selected columns pay for their own additions. All other
columns can be supplied by coins. The final LWE circuit has at most
b gates even though the challenge comparison uses three extra gates. -/
theorem compile {f : Signal} {b : ℕ} (V : Reads)
    (hv' : (↑V : Signals (Input)) ⊆ PublicChallenge.inputs k) (hs : Saves V {f} (b+3))
    (hx : 8*w+5 ≤ (ones x).card) (hz : Sparse (keyOffset k z))
    (p : ↥(live x (tag k e) V) ↪ Fin t) (U : Mask) :
    Builds Short {f ∘ showPair k e x B z Z ∘ fill p U} b := by
  refine LiveColumns.compile x (tag k e) V hv' hs hx _ ?_
    (prepare k hu hv hq hw e x B z Z hz _ p U) ?_
  · exact fun a ha _ _ hh ↦ LiftAccess.fixed k e x B z Z (fill p U) (hv' ha) hh
  intro he X Y
  exact congrArg (showPair k e x B z Z) (ColumnCost.empty p U he X Y)

end

end FormalProof4FHE.LWE.GSWOneCircular.LiveGates
