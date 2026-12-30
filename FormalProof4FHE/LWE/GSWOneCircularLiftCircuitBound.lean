import FormalProof4FHE.LWE.GSWOneCircularFreshLiftSecurity
import FormalProof4FHE.LWE.GSWOneCircularThinBatchCircuit

/-! # Reading a bit of the lifted table with one short addition -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LiftCircuit
open Matrix
open scoped FormalProof4FHE
open GSWSelfKey Prediction
open NativeResize (widen)
open Restriction (Masks)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open HelperEntropy (high)

section

variable {q u v n m c ρ r : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "Q" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v
local notation "Low" => BatchTranscript (ZMod u) n m
variable {l w d a b : ℕ}
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Body" a:arg => Fin m → ZMod a
local notation "View" => BatchTranscript (ZMod v) d a
local notation "Src" => batch v d a w
local notation "Layout" => (Fin d ⊕ Fin b ≃ Fin n)
local notation "Out" => Masks v b a

/-! ## Low digits do not increase the cost of a requested bit -/

theorem decompose (hq : q = u*v) (z : Q) :
    ∃ t : U, ∃ y : V, z = (t.val:Q) + high hq y := by
  let A : Matrix (Fin 1) (Fin 1) Q := Matrix.of fun _ _ ↦ z
  obtain ⟨⟨L,H⟩,h⟩ := (HelperEntropy.join_bijective hq).2 A
  exact ⟨L 0 0,H 0 0,congrArg (fun M ↦ M 0 0) h.symm⟩

/-- Low digits and all translations are fixed once the reduction's
coins are fixed. A requested output bit only needs a short addition. -/
theorem one_bit {X : Type} {S : Signals X} {f : X → V}
    (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    (hf : Has S w f 0) (z : Q) (i : Fin (l+w)) :
    Builds S {fun x ↦ (word (l+w) (high hq (f x) + z)).getLsbD i.val} w := by
  obtain ⟨t,y,hy⟩ := decompose hq z
  let h (x : X) := f x+y
  let U' := wires w h
  have hh : Has U' w h 0 := .wires Set.Subset.rfl
  have hj := HelperEntropy.join_has hu hv hq t hh
  have he (x : X) : high hq (f x) + z = (t.val:Q) + high hq (h x) := by
    rw [hy,show h x = f x+y from rfl, map_add]
    abel
  simp only [he]
  have hs : ∀ g ∈ U', Builds S {g} w := by
    rintro _ ⟨j,rfl⟩
    have hc := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.add
      (S := wires w f) hv f y
      (fun a ha ↦ Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single ⟨⟨a,ha⟩,rfl⟩) j
    simpa only [zero_add] using! hf.series hc
  simpa only [zero_add,one_mul,add_zero] using!
    PublicCircuit.recompile hj hs (f := fun x ↦
      (word (l+w) ((t.val:Q) + high hq (h x))).getLsbD i.val) ⟨i,rfl⟩

/-! ## Reading a lifted block after installing the exterior rows -/

def filled (e : Layout) (x : Bits b) (B : Out) (j : Fin m → Fin a)
    (L : Low) (f : Body q) (X : View) : Raw :=
  widen q L (SplitLift.take j (BlockLWE.install e x B X)) f

/-- Every variable word depends on at most one input word.
The constant includes the exterior response, low digits and shifts. -/
def Cell (q u v d a w : ℕ) [NeZero v] (hq : q = u*v)
    (F : BatchTranscript (ZMod v) d a → ZMod q) :=
  ∃ (y : BatchTranscript (ZMod v) d a → ZMod v) (z : ZMod q),
    Has (batch v d a w) w y 0 ∧ ∀ X, F X = high hq (y X) + z

omit [NeZero q] [NeZero u] in
theorem mask (hq : q = u*v) (e : Layout) (x : Bits b) (B : Out)
    (j : Fin m → Fin a) (L : Low) (f : Body q) (i : Fin n) (h : Fin m) :
    Cell q u v d a w hq (fun X ↦ (filled e x B j L f X).1 i h) := by
  let g (X : View) := Sum.elim X.1 B (e.symm i) (j h)
  have hg : Has Src w g 0 := by
    unfold g
    cases e.symm i with
    | inl r => exact input.mask _ _
    | inr r => exact constant _
  exact ⟨g,((L.1 i h).val:Q),hg,fun X ↦ add_comm _ _⟩

omit [NeZero q] [NeZero u] in
theorem body (hq : q = u*v) (e : Layout) (x : Bits b) (B : Out)
    (j : Fin m → Fin a) (L : Low) (f : Body q) (h : Fin m) :
    Cell q u v d a w hq (fun X ↦ (filled e x B j L f X).2 h) := by
  let y := (binaryEmbed x ᵥ* B) (j h)
  refine ⟨fun X ↦ X.2 (j h), ((L.2 h).val:Q) + high hq y + f h,input.body _,fun X ↦ ?_⟩
  change (L.2 h).val + high hq (X.2 (j h) + y) + f h = _
  rw [map_add]
  abel

theorem cell_bit (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    {F : View → Q} (hf : Cell q u v d a w hq F) (z : Q) (i : Fin (l+w)) :
    Builds Src {fun X ↦ (word (l+w) (F X + z)).getLsbD i.val} w := by
  obtain ⟨g,y,hg,he⟩ := hf
  simp only [he,add_assoc]
  exact one_bit hu hv hq hg (y+z) i

end

end FormalProof4FHE.LWE.GSWOneCircular.LiftCircuit
