import FormalProof4FHE.LWE.GSWOneCircularRequestGatesChoices

/-! # Reuse the permutation after each adaptive request -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RequestGates
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open RowRequests
open IntervalCover.Circuit.Gates.Validation (every)

/-! ## Wiring a table of current positions to all mask bits -/

section

variable {X : Type} {S : Signals X} {r b n m t u l : ℕ}
local notation "Perm" => Equiv.Perm (Fin n)

variable (π : X → Equiv.Perm (Fin n))

def table : Signals X :=
  Set.range (fun ij : Fin n × Fin n ↦ fun x ↦ decide (π x ij.1 = ij.2))

theorem table_in : Positions (S ∪ table π) π 0 := by
  intro i j
  exact ⟨fun x ↦ decide (π x i = j),single (.inr ⟨(i,j),rfl⟩),fun _ ↦ decide_eq_true_iff⟩

theorem table_out (hp : Positions S π b) : Builds S (table π) (n*n*b) := by
  have hh := bank (fun ij : Fin n × Fin n ↦ fun x ↦ decide (π x ij.1 = ij.2))
    (fun ij ↦ (hp ij.1 ij.2).out)
  simpa only [Fintype.card_prod,Fintype.card_fin] using! hh

theorem Gate.wire {f : X → Bool} (h : Gate S (fun x ↦ f x = true) b) :
    Builds S {f} b := by
  obtain ⟨g,hg,he⟩ := h
  exact (show g = f by funext x; exact Bool.eq_iff_iff.mpr (he x)) ▸ hg

variable {q w : ℕ} (c : Fin m → Bool) (F : X → BatchTranscript (ZMod q) n m)

theorem reroute_bit (h : pull F (batch q n m w) ⊆ S) (hp : Positions S π 0)
    (i : Index n m w) :
    Builds S {fun x ↦ bit i (turn c (π x) (F x))} (search n (0+0+1)) := by
  have hh (j : Index n m w) : Builds S {fun x ↦ bit j (F x)} 0 :=
    single (h ⟨_,⟨j,rfl⟩,rfl⟩)
  rcases i with ⟨_|r,j,v⟩
  · exact (hh (none,j,v)).budget (Nat.zero_le _)
  cases he : c j
  · simpa only [bit,turn,he,Bool.false_eq_true,ite_false] using
      (hh (some r,j,v)).budget (Nat.zero_le (search n (0+0+1)))
  have hr := lookup (fun x ↦ π x r)
    (fun a x ↦ bit (some a,j,v) (F x) = true) (hp r)
    (fun a ↦ Gate.of_builds (hh (some a,j,v)))
  simpa only [bit,turn,he,ite_true] using hr.wire

def routeCost (n m w : ℕ) := (n+1)*(m*w)*search n (0+0+1)

theorem reroute (h : pull F (batch q n m w) ⊆ S) (hp : Positions S π 0) :
    Builds S (pull (fun x ↦ turn c (π x) (F x)) (batch q n m w)) (routeCost n m w) := by
  unfold pull batch
  rw [← Set.range_comp]
  simpa only [Index,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,routeCost]
    using! bank _ (reroute_bit π c F h hp)

end

/-! ## Compiling one stage from the previous permutation -/

section

variable {X : Type} {S : Signals X} {r b n m t u l : ℕ}
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Trace" => Fin t ↪ Fin n

variable {Y : Type} {T : Signals Y} {f : X → Y}

theorem feed {v : Y → Bool} (h : Builds S (pull f T) r) (hv : Builds T {v} b) :
    Builds S {v ∘ f} (r+b) := by
  have hh := hv.subst f
  simp only [pull,Set.image_singleton] at hh
  exact h.series hh

theorem Addresses.feed {a : Y → Trace} (ha : Addresses T a b) (h : Builds S (pull f T) r) :
    Addresses S (a ∘ f) (r+b) := by
  intro i j
  obtain ⟨v,hv,he⟩ := ha i j
  exact ⟨_,RequestGates.feed h hv,fun x ↦ he (f x)⟩

theorem extend {A : Signals X} {B : Signals X} (h : Builds (S ∪ A) B r) :
    Builds (S ∪ A) (S ∪ B) r := by
  exact (Builds.parallel (Builds.wires Set.subset_union_left) h).budget (by omega)

end

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "Swap" => Fin u × Fin 1 × Bool ↪ Fin (dimension k)

open NativeWord (ones)
open WordSwap (unequal)

variable {t : ℕ}

local notation "Reader" => StoredParity.Circuit.View k → (Fin t ↪ Fin (dimension k))
local notation "cols" => RowSwap.active k
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)

local notation "Perm" => Equiv.Perm (Fin (dimension k))
local notation "wiring" => routeCost (dimension k) (count k) (width k)
local notation "inputs" π:arg => Set.union (StoredParity.Circuit.wires k) (table π)

noncomputable def presented (π : O → Perm) (X : O) :=
  save (turn cols (π X) (readRaw X))

theorem present (π : O → Perm) : Builds (inputs π) (pull (presented k π) S) wiring := by
  have hi : pull readRaw (batch (modulus k) N M W) ⊆ (inputs π) := Set.subset_union_left
  have hh := reroute π cols readRaw hi (table_in π)
  unfold StoredParity.Circuit.wires stored
  unfold pull at *
  rw [Set.image_image]
  simpa only [Function.comp_def,presented,readView_storeTranscript] using! hh

noncomputable def current (a : Reader) (s : Ks) (L : Swap) (j : ℕ) (X : O) :=
  state cols s L (a ∘ save) (readRaw X) j

def stageCost (n m w r : ℕ) := n*n*stepCost n (routeCost n m w+r)

theorem stage (a : Reader) (s : Ks) (L : Swap) (ht : t ≤ N)
    (ha : Addresses S a r) (i : Fin t) :
    Builds (inputs (current k a s L i.val)) (inputs (current k a s L (i.val+1)))
      (stageCost N M W r) := by
  let π := current k a s L i.val
  have hh := ha.feed (present k π)
  have hp := step_gate s L _ π ht hh (table_in π) i
  have he : current k a s L (i.val+1) =
      (fun x ↦ step s L (a (presented k π x)) i (π x)) := by
    funext X
    exact state_step cols s L _ (readRaw X) i
  rw [he]
  exact extend (table_out _ hp)

def simulation (n m w r : ℕ) := n*stageCost n m w r+routeCost n m w

theorem length_le (a : Reader) : t ≤ N := by
  simpa using Fintype.card_le_of_injective _ (a (save 0)).injective

theorem view_size (a : Reader) (s : Ks) (L : Swap) (ha : Addresses S a r) :
    Builds S (pull (RowRequests.view k a s L) S) (simulation N M W r) := by
  have ht := length_le k a
  have stages (i : ℕ) (hi : i ≤ t) :
      Builds S (inputs (current k a s L i)) (i*stageCost N M W r) := by
    induction i with
    | zero =>
      have hh : Positions S (current k a s L 0) 0 := fun i j ↦ fixed (i = j)
      have h₀ : Builds S S 0 := .wires (fun _ h ↦ h)
      simpa only [zero_mul,mul_zero,zero_add] using! h₀.parallel (table_out _ hh)
    | succ i ih =>
      rw [Nat.succ_mul]
      exact (ih (Nat.le_of_succ_le hi)).series (stage k a s L ht ha ⟨i,hi⟩)
  exact ((stages t le_rfl).series (present k (current k a s L t))).budget
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _)

end

end FormalProof4FHE.LWE.GSWOneCircular.RequestGates
