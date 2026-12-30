import FormalProof4FHE.LWE.GSWOneCircularLiftViewSecurity

/-! # Charging both the key and the challenge at the small width -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LiftGates
open scoped FormalProof4FHE
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWAccumulator GSWMasking
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Restriction (Masks)
open PublicChallenge (levels entry)
open LiftCircuit (cell_bit)
open LiftView (select couple)
open IntervalCover (errors)
open TicketShift (label)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "q" => modulus k
local notation "g" => native k
local notation "S" => StoredParity.Circuit.wires k
local notation "Obs" => HelperEntropy.Observation k
local notation "view" => StoredParity.Circuit.View k
local notation "R" => ZMod (modulus k)
local notation "Row" => Fin (dimension k+1)
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
variable (χ : ProbComp (ZMod (modulus k)))
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)
local notation "I" => Fin (publicSamples k) → Bool

variable {u v r d l w : ℕ} [NeZero u] [NeZero v]
local notation "Sample" => BatchTranscript (ZMod v) d (M+C)
local notation "SG" => batch v d (M+C) w
local notation "Exterior" => Masks v (N-d) (M+C)
local notation "Seed" => FreshLift.Coins u N M C r (I)
local notation "Layout" => (Fin d ⊕ Fin (N-d) ≃ Fin N)

def showPair (e : Layout) (x : Bits (N-d)) (B : Exterior) (z : Obs) (Z : Seed)
    (X : Sample) : Input :=
  Function.uncurry (couple k z)
    (FreshLift.build q (select k) Z (BlockLWE.install e x B X))

variable (hu : u = 2^l) (hv : v = 2^w) (hq : modulus k = u*v) (hw : width k = l+w)
  (e : Fin d ⊕ Fin (dimension k-d) ≃ Fin (dimension k)) (x : Bits (dimension k-d))
  (B : Masks v (dimension k-d) (count k + (dimension k+1) * levels k))
  (z : HelperEntropy.Observation k)
  (Z : FreshLift.Coins u (dimension k) (count k) ((dimension k+1) * levels k)
    r (Fin (publicSamples k) → Bool))

include hu hv hq hw

theorem read_bit {F : Sample → R} (hf : LiftCircuit.Cell q u v d (M+C) w hq F)
    (y : R) (h : Fin W) :
    Builds SG {fun X ↦ (word W (F X+y)).getLsbD h.val} w := by
  have hh := cell_bit hu hv hq hf y (h.cast hw)
  rw [Fin.val_cast,← hw] at hh
  exact hh

theorem key_bit (f : view → Bool) (hf : f ∈ S) :
    Builds SG {fun X ↦ f (showPair k e x B z Z X).1} w := by
  obtain ⟨_,⟨⟨i,j,h⟩,rfl⟩,rfl⟩ := hf
  simp only [showPair,Function.uncurry,couple,Function.comp_def,readView_storeTranscript]
  cases i with
  | none =>
    exact read_bit k hu hv hq hw (LiftCircuit.body hq e x B (Fin.castAdd C)
      Z.1 (errors r Z.2.2.1) j) (z.2 j) h
  | some i =>
    exact read_bit k hu hv hq hw (LiftCircuit.mask hq e x B (Fin.castAdd C)
      Z.1 (errors r Z.2.2.1) i j) (z.1 i j) h

theorem input_bit (f : Input → Bool) (hf : f ∈ PublicChallenge.inputs k) :
    Builds SG {f ∘ showPair k e x B z Z} w := by
  rcases hf with ⟨a,ha,rfl⟩ | ⟨⟨bit,i,j⟩,h,rfl⟩
  · exact key_bit k hu hv hq hw e x B z Z a ha
  let y (i : Row) := gadgetOffset g (dimension := N) bit j i
  let L := Z.2.1
  let t : Fin C → R := fun j ↦ label q Z.2.2.1 (select k (Z.2.2.2 j))
  simp only [Function.comp_def,entry,showPair,Function.uncurry,couple,
    ciphertextFromCore,ciphertextView_storeCiphertext, Matrix.add_apply, Matrix.of_apply]
  cases i using Fin.cases with
  | zero =>
    exact read_bit k hu hv hq hw (LiftCircuit.body hq e x B (Fin.natAdd M) L t j) (y 0) h
  | succ i =>
    exact read_bit k hu hv hq hw (LiftCircuit.mask hq e x B (Fin.natAdd M) L t i j) (y i.succ) h

def bill (w n : ℕ) := (n+1)*w+n

/-- A single-output test with n gates uses at most n+1 input
bits. No subset sums have to be evaluated on variable wires. -/
theorem compile {n : ℕ} {f : Input → Bool} (hf : Builds (PublicChallenge.inputs k) {f} n) :
    Builds SG {f ∘ showPair k e x B z Z} (bill w n) := by
  refine PublicCircuit.recompile (hf.subst (showPair k e x B z Z)) ?_ (Set.mem_image_of_mem _ rfl)
  rintro _ ⟨a,ha,rfl⟩
  exact input_bit k hu hv hq hw e x B z Z a ha

end

end FormalProof4FHE.LWE.GSWOneCircular.LiftGates
