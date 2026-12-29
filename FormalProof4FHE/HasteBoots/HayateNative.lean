module
public import FormalProof4FHE.HasteBoots.HayateEquality
public import FormalProof4FHE.HasteBoots.HayateSchedule

@[expose] public section
/-!
# Instantiating the three PQ128 role programs

The shapes fix the number of product terms, gate-dependent equality
tests, GKR heights and packed rounds. The affine sources, public
lookup table descriptions, commitments, messages and normalization
maps are inputs to the model. Binding these inputs to the PBS circuit
and to the serialized transcript remains a separate requirement.
-/
namespace FormalProof4FHE.HasteBoots.HayateNative

open HayateAtomic (V)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateMatrix (Source)
open HayateHadamard (shape Factor)
open HayateRegistry (Registry)
open HayateGkr (Output)
open HayateComponent (Component)
open HayateEquality (Track)
open HayateSchedule
open HayateStage (mainBill keyBill)
open HayateRole (Role)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure Batch where
  pred : ℕ
  multiple : 1 ≤ pred
  size : pred+1 ≤ 1024
  bits : ℕ
  fits : pred+1 ≤ 2^bits
  minimal : 2^(bits-1) < pred+1

namespace Batch

abbrev gates (b : Batch) := b.pred + 1
abbrev rows16 (b : Batch) := 66*b.gates+96
abbrev rows17 (b : Batch) := 60*b.gates+96
abbrev keyRows (b : Batch) := 26*b.gates+13

theorem limits (b : Batch) :
    b.bits ≤ 10 ∧ b.rows16 ≤ 138*1024+192 ∧ b.rows17 ≤ 138*1024+192 := by
  have sz := b.size
  have min := b.minimal
  unfold rows16 rows17 gates
  by_cases h : b.bits ≤ 10
  · omega
  have : 2^10 ≤ 2^(b.bits-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Batch

variable {r d g n j : ℕ} {bs : List Bool} {X Y : Type}

/-- The same two-input, one-output multiplication shape is used for
    monomials and extraction against the public mask and target. -/
structure Product (r d n : ℕ) where
  messages : HayateZero.Proof (shape 1) n
  tables : Factor 1 → Source r d (n+1)
  values : Factor 1 → V

def Product.part (a : Product r d n) (p : Pool (Tuple r)) :
    Component p d bs (HayateZero.Result n) (List.replicate (n+2) false) :=
  Component.zero p _ a.messages a.tables a.values

def accTrack (i : Fin 3) : Track 18 :=
  if i.val < 2 then Track.endpoints else Track.full 18

structure FusedGate (r : ℕ) where
  residual : ∀ i, Source r 18 (accTrack i).vars
  mono : Product r 18 17

structure Prefix (r k e : ℕ) where
  mono : Product r 18 (17+e)
  finalSum : Fin k → Source r 18 (Track.full 8).vars

abbrev FusedOut (k : ℕ) := Fin k → (Fin 18 → V) × HayateZero.Result 17
abbrev PrefixOut (e : ℕ) := HayateZero.Result (17+e) × (Fin 8 → V)
abbrev KeyOut (k : ℕ) := (Fin k → Fin 8 → V) × HayateProducts.Result 7

/-- The registry and PCS queries can depend on all earlier coins.
    The candidate pool must be the list of the opening's received word. -/
structure Backend (r d g j n : ℕ) (p : Pool (Tuple r)) (bs : List Bool)
    (X Y : Type) (layout : HayateStack.Layout) where
  registry : X → Registry r d g j n
  address : ∀ x, (registry x).layout = layout
  view : ∀ (x : X) (out : Output j n), Y → Registry.View (registry x) bs out.tree.point
  same : ∀ x out y, (view x out y).stage.code.list (view x out y).stage.ys = p.list

variable (b : Batch)

structure Fused (b : Batch) (g : ℕ) where
  pool : Pool (Tuple b.rows16)
  shared : HayateProducts.Proof b.rows16 18 17 16 b.pred
  gates : Fin b.gates → FusedGate b.rows16
  backend : Backend b.rows16 18 g 17 (20+b.bits) pool (mainBill b.rows16)
    (HayateProducts.Result 17) (FusedOut b.gates) (HayateStack.roundOuter b.bits)

structure Prefixed (b : Batch) (g : ℕ) where
  pool : Pool (Tuple b.rows17)
  shared : HayateProducts.Proof b.rows17 18 17 16 b.pred
  extra : Prefix b.rows17 b.gates b.bits
  backend : Backend b.rows17 18 g 17 (20+b.bits) pool (mainBill b.rows17)
    (HayateProducts.Result 17) (PrefixOut b.bits) (HayateStack.roundOuter b.bits)

structure Switching (b : Batch) (g : ℕ) where
  pool : Pool (Tuple b.keyRows)
  input : Fin b.gates → Source b.keyRows 11 (Track.full 8).vars
  shared : HayateProducts.Proof b.keyRows 11 7 13 b.pred
  extracts : Fin b.gates → Product b.keyRows 11 7
  backend : Backend b.keyRows 11 g 12 (10+b.bits) pool keyBill
    (KeyOut b.gates) (Fin b.gates → HayateZero.Result 7) (HayateStack.switching b.bits)

abbrev Main16 (b : Batch) (g : ℕ) :=
  Role b.rows16 18 g 17 (20+b.bits) (mainBill b.rows16)
    (HayateProducts.Result 17) (FusedOut b.gates) mainEarly (fusedLate b.gates)
abbrev Main17 (b : Batch) (g : ℕ) :=
  Role b.rows17 18 g 17 (20+b.bits) (mainBill b.rows17)
    (HayateProducts.Result 17) (PrefixOut b.bits) mainEarly (prefixLate b.bits)
abbrev Key (b : Batch) (g : ℕ) :=
  Role b.keyRows 11 g 12 (10+b.bits) keyBill
    (KeyOut b.gates) (Fin b.gates → HayateZero.Result 7) (keyEarly b.gates) (keyLate b.gates)

def fusedRole (a : Fused b g) : Main16 b g :=
  ⟨a.pool,Component.products a.pool a.shared,a.backend.registry,
    fun _ _ => Component.array (fun i =>
      (HayateEquality.component a.pool accTrack (a.gates i).residual).thenDo
        (fun _ => (a.gates i).mono.part a.pool)),
    a.backend.view,a.backend.same⟩

def prefixRole (a : Prefixed b g) : Main17 b g :=
  ⟨a.pool,Component.products a.pool a.shared,a.backend.registry,
    fun _ _ => (a.extra.mono.part a.pool).thenDo fun _ =>
      HayateEquality.component a.pool (fun _ : Fin b.gates => Track.full 8) a.extra.finalSum,
    a.backend.view,a.backend.same⟩

def keyRole (a : Switching b g) : Key b g :=
  ⟨a.pool,(Component.array (fun i => HayateEquality.component a.pool
      (fun _ : Unit => Track.full 8) (fun _ => a.input i))).thenDo
    (fun _ => Component.products a.pool a.shared),a.backend.registry,
    fun _ _ => Component.array (fun i => (a.extracts i).part a.pool),
    a.backend.view,a.backend.same⟩

theorem budget :
    HayateVerifier.Format.Cost (fused b.gates b.bits b.rows16) 133 ∧
    HayateVerifier.Format.Cost (prefixed b.bits b.rows17) 133 ∧
    HayateVerifier.Format.Cost (switching b.gates b.bits) 133 := by
  obtain ⟨bits,a,c⟩ := b.limits
  exact ⟨(price b.size bits a).1,(price b.size bits c).2⟩

end
end FormalProof4FHE.HasteBoots.HayateNative
