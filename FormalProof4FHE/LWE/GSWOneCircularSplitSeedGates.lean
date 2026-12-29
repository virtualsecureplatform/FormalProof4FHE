import FormalProof4FHE.LWE.GSWOneCircularSplitSeedComparison
import FormalProof4FHE.LWE.GSWOneCircularNativeCoupledGates

/-! # Two public input tables for the compiled polynomial observer -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SplitSeed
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
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily split_low split_large bits_fit scale_power scales)
open HelperEntropy (modulus_split)
open Recycle (rows encode)
open TableSeed (charge table Masks Errors Bounded)
open NativeTriangle (move)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## Using the two input tables on separate circuits -/

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open NativeCoupled (joint)
open NativeTriangle (down raise_size expand_size gates per)
open NativeResize (liftTest loadBatch)
open Recycle (recycle)

section

variable {X Y : Type} {S : Signals X} {T : Signals Y} {q w n r b : ℕ}

theorem word_pull {g : X → ZMod q} (π : Y → X) (ht : pull π S ⊆ T)
    (hg : Has S w g b) : Has T w (fun y ↦ g (π y)) b := by
  have hh := (Builds.wires ht).series (hg.subst π)
  rw [zero_add] at hh
  refine (hh.series (.wires ?_)).budget (Nat.add_zero _).le
  rintro _ ⟨i,rfl⟩
  exact ⟨_,⟨i,rfl⟩,rfl⟩

theorem batch_pull {g : X → BatchTranscript (ZMod q) n r} (π : Y → X)
    (ht : pull π S ⊆ T) (hg : BatchSize S w g b) :
    BatchSize T w (fun y ↦ g (π y)) b :=
  ⟨fun i j ↦ word_pull _ ht (hg.mask i j),fun j ↦ word_pull _ ht (hg.body j)⟩

end

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Batch" => BatchTranscript (ZMod q) d (errorCount g n pub)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "W" => UniformInterval.sample q

local notation "Grid" => BatchTranscript (ZMod u) d (errorCount g n pub)
local notation "Tape" => Recycle.Coins (d.choose 2) (errorCount g n pub)
local notation "Shifts" => Fin (errorCount g n pub) → ZMod q

def compute (l v : ℕ) (c : Tape) (L : Grid) (f : Shifts) (X : Tri × Tri) : Batch :=
  NativeResize.widen q L (recycle (down v X.1) c) f + NativeTriangle.correction e g pub a l X.2

variable {i w W' : ℕ}

omit [NeZero v] [NeZero p] in
theorem prepared (hq : q = 2^W') (hp : p = 2^w) (hv : v = 2^i)
    (hl : l = 2^(W'-w)) (hu : u = 2^(W'-i)) (he : q = l*p) (ha : q = u*v)
    (hi : i ≤ w) (hw : w ≤ W') (c : Tape) (L : Grid) (f : Shifts) :
    Builds (joint (batch p d N w))
      (pull (compute (p := p) e g pub a l v c L f) (batch q d M W')) (gates d M N i W') := by
  have hr := batch_pull Prod.snd (T := joint (batch p d N w)) Set.subset_union_right
    (raise_size (n := d) (r := N) hl hp he)
  have hs := batch_pull Prod.fst (T := joint (batch p d N w)) Set.subset_union_left
    (expand_size (p := p) hu hv hi ha c L f)
  rw [Nat.sub_add_cancel hw] at hr
  rw [Nat.sub_add_cancel (hi.trans hw)] at hs
  have hc := core hq e a g pub hr
  apply bundle
  constructor
  · intro x y
    exact (plus hq (hs.mask x y) (negate hq (hc.mask x y))).budget (by unfold per; omega)
  intro y
  exact (plus hq (hs.body y) (hc.body y)).budget (by unfold per; omega)

omit [NeZero p] in
theorem randomized (hq : q = 2^W') (hp : p = 2^w) (hv : v = 2^i)
    (hl : l = 2^(W'-w)) (hu : u = 2^(W'-i)) (he : q = l*p) (ha : q = u*v)
    (hi : i ≤ w) (hw : w ≤ W') (R t : ℕ)
    {F : Funs} {s : ℕ} (hf : Mixture (batch q d M W') F s) :
    Mixture (joint (batch p d N w))
      (fun X ↦ applyTo e g pub a l u v R t F X.1 X.2) (gates d M N i W' + s) := by
  let tape : ProbComp (Tape × Grid × (Shifts)) := do
    let c ← $ᵗ Tape
    let L ← $ᵗ Grid
    let f ← ProbComp.sampleIID M (W R t)
    return (c,L,f)
  let J := fun (x : Tape × Grid × (Shifts)) ↦ compute (p := p) e g pub a l v x.1 x.2.1 x.2.2
  have hh : (fun X : Tri × Tri ↦ applyTo e g pub a l u v R t F X.1 X.2) =
      fun X ↦ tape >>= fun x ↦ F (J x X) := by
    funext X
    simp only [applyTo,NativeTriangle.test,liftTest,loadBatch,move,tape,J,compute,
      bind_assoc,LawfulMonad.pure_bind]
  rw [hh]
  exact IntervalCover.Circuit.randomized tape J F
    (fun x ↦ prepared e g pub a hq hp hv hl hu he ha hi hw x.1 x.2.1 x.2.2) hf

end

end

/-! ## Polynomial circuit size on pairs of triangular tables -/

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "a" => cutoff k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "E" => NativeTriangle.split m k
local notation "wire" => StoredParity.Circuit.wires k

local notation "v" => 2^(scale k + atRoot k)
local notation "rand" => SparseFlip.randomize k

local notation "q" => modulus k
local notation "W" => width k
local notation "w" => width (atRoot k)
local notation "r" => scale k + atRoot k
local notation "signal" => NativeCoupled.joint (NativeTriangle.signals m k)

abbrev signals := signal

theorem efficient (hk : ok) (P : Polynomial ℕ) (D : offer) (hd : Mixture wire D (P.eval k)) :
    Mixture (signals m k) (judge m k D)
      ((NativeTriangle.budget (SparseFlip.budget P)).eval k) := by
  obtain ⟨hr,hs,hw⟩ := bits_fit k hk
  obtain ⟨I,hI,z,f,hz,ht,hf,he⟩ := randomized E g pub a
    (show q = 2^W by unfold modulus; rfl) (show modulus idx = 2^w by unfold modulus; rfl)
    (show v = 2^r from rfl) rfl rfl (modulus_split k hk) (split_large k hk)
    (hr.trans hs) hw rad retry
    (NativeTriangle.exterior m k (SparseFlip.budget P) (rand D) (SparseFlip.random_gates k P D hd))
  exact ⟨I,hI,z,f,hz,ht,fun i ↦ (hf i).budget
    (NativeTriangle.gate_bound m k hk (SparseFlip.budget P)),he⟩

end

section

variable (m : DimFamily) {S R J : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (R i)]
    [∀ i, Fintype (J i)] [∀ i, Nonempty (R i)] (X : ∀ i, S i → Bits (m.len i))
    (Y Z : ∀ i, S i → R i → NativeTriangle.Table m i) (label : ∀ i, S i → J i)
    (W : ∀ i, J i → R i → NativeTriangle.Table m i)

def Secure :=
  ∀ (P : Polynomial ℕ)
    (F : ∀ i, NativeTriangle.Table m i × NativeTriangle.Table m i → ProbComp Bool),
    (∀ᶠ i in atTop, Mixture (signals m i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal |difference m i (Y i) (Z i) (label i) (W i) (F i)|)

theorem sufficient (hl : Hard twoWidths) (hx : Within m X J)
    (ha : Good m Y) (hy : Source m X Y false) (hz : Source m X Z true)
    (hs : Secure m Y Z label W) : Circular := by
  apply (circular_iff m X Y Z label W hl hx ha hy hz).mpr
  intro P D hd
  exact hs (NativeTriangle.budget (SparseFlip.budget P)) (fun i ↦ judge m i (D i))
    (smaller.mono fun i hi ↦ efficient m i hi P (D i) (hd i))

end

end FormalProof4FHE.LWE.GSWOneCircular.SplitSeed
