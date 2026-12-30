import FormalProof4FHE.LWE.GSWOneCircularBitContractionRisk

/-! # Composing contractions with shared public wires -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BitContraction
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open Recycle (pack)
open FreeSet (aux)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OnePairPhase (Cost)

open PublicRefresh (row put)

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

def insert (c : Col) (F : Map) (X : Tr) := put k c X (F X)

def Packed (c : Col) (F : Map) (r : ℕ) := Builds W (pull (insert k c F) W) r

theorem read {c : Col} {F : Map} {r : ℕ} (h : Packed k c F r) : Cost k F r := by
  have hg := PublicRefresh.compose k (G := insert k c F) h (PublicRefresh.read_cost k c)
  simpa only [insert,PublicRefresh.read,add_zero] using hg

noncomputable def stage (P : Polynomial ℕ) :=
  OnePairPhase.size (AverageRefresh.work P)

theorem pack (c : Col) (P : Polynomial ℕ) {F : Map} (hf : Cost k F ((AverageRefresh.work P).eval k)) :
    Packed k c F ((stage P).eval k) := by
  rw [stage,OnePairPhase.size,Polynomial.eval_mul]
  exact (bundle (PublicRefresh.supply k c hf)).budget (OnePairPhase.work k _)

theorem base (c : Col) (P : Polynomial ℕ) {F : Map} (hf : Cost k F (P.eval k)) :
    Packed k c F ((stage P).eval k) := by
  have h : P.eval k ≤ (AverageRefresh.work P).eval k :=
    (Nat.le_add_left _ _).trans (AverageRefresh.budget k P)
  exact pack k c P ⟨fun i ↦ (hf.1 i).budget h,hf.2.budget h⟩

theorem next_cost (c l : Col) (m : ℕ) (u : Coin m) (P : Polynomial ℕ)
    {G : Map} (hg : Cost k G (P.eval k)) :
    Cost k (follow k c l m u G) ((AverageRefresh.work P).eval k) := by
  have hd : Cost k (fun _ ↦ dither k m u) 0 :=
    ⟨fun i ↦ constant ((dither k m u).1 i),constant ((dither k m u).2)⟩
  have hs := AverageRefresh.add k (PublicRefresh.read_cost k c) (PublicRefresh.read_cost k l)
  rw [zero_add] at hs
  let T := fun X ↦ put k c X (row k c X + row k l X + dither k m u)
  have ht : Builds W (pull T W) ((d+1)*n*w*(adder w + adder w)) :=
    bundle (PublicRefresh.supply k c (AverageRefresh.add k hs hd))
  have hh := PublicRefresh.compose k ht hg
  exact ⟨fun i ↦ (hh.1 i).budget (AverageRefresh.budget k P),
    hh.2.budget (AverageRefresh.budget k P)⟩

theorem extend (l : Col) (m : ℕ) (u : Coin m) (P : Polynomial ℕ)
    {c : Col} {F G : Map} {r : ℕ} (hf : Packed k c F r) (hg : Cost k G (P.eval k)) :
    Packed k c (join k c l m u F G) (r + (stage P).eval k) := by
  have ht := pack k c P (next_cost k c l m u P hg)
  unfold Packed at *
  have hh := hf.series (ht.subst (insert k c F))
  simpa only [pull,Set.image_image,Function.comp_def,insert,join,PublicRefresh.write] using! hh

end

end FormalProof4FHE.LWE.GSWOneCircular.BitContraction
