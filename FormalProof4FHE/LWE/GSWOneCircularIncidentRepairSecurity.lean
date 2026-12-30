import FormalProof4FHE.LWE.GSWOneCircularIncidentRepairFilling

/-! # An efficient correction for input-dependent marked products -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IncidentRepair
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux)

open SeedTransform (Maps Built Admissible)

open SeedRepair (Often)

/-! ## Compiling the patch from the two orientation flags -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Tags" => Fin (Nat.choose (aux k) 2) → Option Bool

open IntervalCover.Circuit.Gates.Validation (select)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (bit)

def Shows (L : Tr → Tags) (u : ℕ) :=
  ∀ c o, Builds W {fun X ↦ decide (L X c = some o)} u

theorem unpack {Z : Tr → Tr} {u : ℕ} (hz : Builds W (pull Z W) u) :
    BatchSize W w Z u := by
  constructor
  · intro i j
    refine Builds.budget (.series hz (.wires ?_)) (Nat.add_zero _).le
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨(some i,j,x),rfl⟩,rfl⟩
  intro j
  refine Builds.budget (.series hz (.wires ?_)) (Nat.add_zero _).le
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨(none,j,x),rfl⟩,rfl⟩

theorem conditional {L : Tr → Tags} {u : ℕ} (hl : Shows k L u) (c : Col) (o : Bool)
    (x : ZMod p) :
    Has W w (fun X ↦ if L X c = some o then x else 0) (w*(u+1)) := by
  simpa only [decide_eq_true_eq,add_zero] using select («w» := w) (hl c o) (constant x)

def work (D T U C : ℕ) :=
  (D+1)*D.choose 2*T*(U+(T*(C+1)+T*(C+1)+adder T)+adder T)

theorem efficient {Z : Tr → Tr} {L : Tr → Tags} {u z : ℕ}
    (hz : Builds W (pull Z W) z) (hl : Shows k L u) (r : Ks) :
    Builds W (pull (apply k Z L r) W) (work d w z u) := by
  have hq : p = 2^w := by unfold modulus; rfl
  have hs := unpack k hz
  unfold work
  apply bundle
  constructor
  · intro i c
    exact plus hq (hs.mask i c) (plus hq
      (conditional k hl c true (charge k (Half.pair c).1 (Half.pair c).2 r i))
      (conditional k hl c false (charge k (Half.pair c).2 (Half.pair c).1 r i)))
  intro c
  exact (hs.body c).budget (by omega)

end

/-! ## Sufficiency of partial tables with a small set of charged vertices -/

section

open Tangent.Clique.Direct.Flip.Original (size size_eq)
noncomputable def budget (P Q : Polynomial ℕ) :=
  let x := (Polynomial.X + 1)^2
  let y := x * (4*x + 2)
  (size+1)*size^2*x*(P+(x*(Q+1)+x*(Q+1)+y)+y)

theorem bound (k : ℕ) (P Q : Polynomial ℕ) :
    work (aux k) (width (FreeSet.index k)) (P.eval k) (Q.eval k) ≤
      (budget P Q).eval k := by
  have hd := IntervalTriangle.room k
  have hw := (IntervalTriangle.widths k).2.2
  have hn : (aux k).choose 2 ≤ (dimension k)^2 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,size_eq]
  unfold work adder
  change _ ≤ (dimension k+1)*dimension k^2*width k*
    (P.eval k+(width k*(Q.eval k+1)+width k*(Q.eval k+1)+width k*(4*width k+2))+
      width k*(4*width k+2))
  gcongr

abbrev Labels := ∀ i, IntervalTriangle.Table i → Fin ((aux i).choose 2) → Option Bool

def Visible (L : Labels) (Q : Polynomial ℕ) := ∀ i, Shows i (L i) (Q.eval i)

theorem family (Z : Maps) (L : Labels) (hl : OuterLWE.Secure FreeSet.index aux)
    (ha : Admissible Z) {P Q : Polynomial ℕ} (hb : Built Z P) (hv : Visible L Q)
    {z : ℕ} (ho : Often (fun i ↦ Partial i z (Z i) (L i))) :
    Operational.Reusable noise ∧ Full := by
  refine SeedRepair.vertices Z (fun i ↦ apply i (Z i) (L i)) hl ha
    (C := budget P Q) ?_ ?_ (z := z) ?_
  · exact fun i r ↦ (efficient i (hb i) (hv i) r).budget (bound i P Q)
  · exact Eventually.of_forall fun i ↦ keeps i (Z i) (L i)
  obtain ⟨D,hD⟩ := ho
  refine ⟨D,?_⟩
  filter_upwards [hD] with i hi
  refine hi.trans (mul_le_mul_of_nonneg_left (UniversalShuffle.integrate _ ?_)
    (Nat.cast_nonneg _))
  intro X
  split
  · rw [ite_eq_left (restore i ‹_›)]
  split <;> norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.IncidentRepair
