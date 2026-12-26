import FormalProof4FHE.LWE.GSWOneCircularNativeOrientationAction

/-! # Circuit costs of normalization and reconstruction -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOrientation
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

section


open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "O" => StoredParity.Circuit.View k
local notation "loadView" => unpack (native k) (publicSamples k) (n := N)
local notation "W" => width k
local notation "Joint" => StoredParity.Circuit.View k × Bits (dimension k)
open GSWQuadraticPreimageGSW

local notation "cells" => Index N M W
open Tangent.Clique.Direct.Flip.Original (size size_eq)

def unpacked (X : O) : Joint := (save (normal k (loadView X)), select k (loadView X))

def pack (Y : Joint) : O := save (act k Y.2 (loadView Y.1))

def pairSignals : Signals (Joint) :=
  pull Prod.fst S ∪ Set.range (fun i : Fin N ↦ fun x : Joint ↦ x.2 i)

theorem mux {L : Type} {T : Signals L} {c y z : L → Bool} {a : ℕ}
    (hc : c ∈ T) (hy : Builds T {y} a) (hz : Builds T {z} a) :
    Builds T {fun x ↦ if c x then y x else z x} (a+a+3) := by
  convert Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine
    (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine (single hc) hy (· && ·))
    (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine (single hc) hz
      (fun b u ↦ !b && u)) (· || ·) using 1
  all_goals try omega
  congr 1
  funext x
  cases c x <;> simp

local notation "price" => Polynomial.eval k (NativeFlip.cost 0)

theorem fixed_gate (b : Bool) (j : cells) :
    Builds S {fun X ↦ bit j (act k (fun _ ↦ b) (loadView X))} (price) := by
  have hh := bundle (NativeFlip.raw_size k (NativeBias.pattern (fun _ ↦ b)))
  rw [NativeFlip.cost_eval,Polynomial.eval_zero]
  refine Builds.series hh (Builds.wires ?_)
  exact Set.singleton_subset_iff.mpr ⟨_,⟨j,rfl⟩,rfl⟩

theorem choose_gate {L : Type} {T : Signals L} {Y : L → O} (hY : pull Y S ⊆ T)
    (c : L → Ks) (hc : ∀ i, (fun x ↦ c x i) ∈ T) (j : cells) :
    Builds T {fun x ↦ bit j (act k (c x) (loadView (Y x)))} (price + price + 3) := by
  obtain ⟨i,hi⟩ := by_column k j
  have hd (b : Bool) : Builds T {fun x ↦ bit j (act k (fun _ ↦ b)
      (loadView (Y x)))} (price) := by
    have he := (fixed_gate k b j).subst Y
    unfold pull at he
    rw [Set.image_singleton] at he
    exact NativeShift.widen he hY
  convert mux (hc i) (hd true) (hd false) using 1
  congr 1
  funext x
  rw [hi (c x)]
  cases c x i <;> simp

noncomputable def charge :=
  (size+1) * rowPolynomial * (Polynomial.X+1)^2 *
    (NativeFlip.cost 0 + NativeFlip.cost 0 + 3)

theorem charge_eval : charge.eval k = (N+1)*M*W*(price + price + 3) := by
  simp only [charge,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,size_eq,rowPolynomial_eval]
  rfl

theorem dynamic {L : Type} {T : Signals L} {Y : L → O} (hY : pull Y S ⊆ T)
    (c : L → Ks) (hc : ∀ i, (fun x ↦ c x i) ∈ T) :
    Builds T (pull (fun x ↦ save (act k (c x) (loadView (Y x)))) S) (charge.eval k) := by
  let G := fun x ↦ save (act k (c x) (loadView (Y x)))
  have he : pull G S = Set.range (fun j : cells ↦ fun x ↦
      bit j (act k (c x) (loadView (Y x)))) := by
    unfold StoredParity.Circuit.wires stored pull batch G
    rw [Set.image_image,← Set.range_comp]
    simp only [Function.comp_def,readView_storeTranscript]
  change Builds T (pull G S) _
  rw [he,charge_eval]
  simpa only [Index,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,mul_assoc] using
    bank _ (choose_gate k hY c hc)

theorem unpacked_size : Builds S (pull (unpacked k) (pairSignals k)) (charge.eval k) := by
  have h₁ : Builds S (pull (fun X ↦ (unpacked k X).1) S) (charge.eval k) := by
    refine dynamic k (Y := id) ?_ (fun X ↦ select k (loadView X)) (select_wire k)
    rintro _ ⟨f,hf,rfl⟩
    exact hf
  have h₂ : Builds S (Set.range (fun i : Fin N ↦ fun X ↦ select k (loadView X) i)) 0 := by
    apply Builds.wires
    rintro _ ⟨i,rfl⟩
    exact select_wire k i
  have he := Builds.parallel h₁ h₂
  rw [add_zero] at he
  unfold pairSignals pull
  rw [Set.image_union,Set.image_image,← Set.range_comp]
  exact he

theorem pack_size : Builds (pairSignals k) (pull (pack k) S) (charge.eval k) :=
  dynamic k (Y := Prod.fst) Set.subset_union_left Prod.snd (fun i ↦ Or.inr ⟨i,rfl⟩)

theorem prepend {X Y : Type} {T : Signals X} {V : Signals Y}
    {d : X → ProbComp Bool} {G : Y → X} {m b : ℕ}
    (hd : Mixture T d b) (hg : Builds V (pull G T) m) :
    Mixture V (d ∘ G) (m+b) := by
  obtain ⟨I,hI,μ,f,hp,h1,hf,ha⟩ := hd
  refine ⟨I,hI,μ,fun i ↦ f i ∘ G,hp,h1,?_,fun x ↦ ha (G x)⟩
  intro i
  have hr := (hf i).subst G
  rw [show pull G {f i} = {f i ∘ G} from Set.image_singleton] at hr
  exact .series hg hr

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeOrientation
