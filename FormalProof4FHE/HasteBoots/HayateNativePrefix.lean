module
public import FormalProof4FHE.HasteBoots.HayateRolePrefix
public import FormalProof4FHE.HasteBoots.HayateComponentPrefix

@[expose] public section
/-!
# Prefix projections of the native gate components

The single-gate verifier has no shared fold challenge. A batch
uses six repetitions with gate bits included in the prefix product.
All submissions following GKR may depend on the earlier responses.
-/
namespace FormalProof4FHE.HasteBoots.HayateNativePrefix

open HayateGuide (Guide)
open HayateRolePrefix (Early Late)
open HayateNative (Batch Fused Prefixed Switching KeyOut fusedRole prefixRole keyRole)
open HayateGkr (Output)
open HayateComponentPrefix (pair product plain fused prefixed input)
open HayateStage (mainBill keyBill)
open HayatePackedPrefix (shared)
open HayateAtomic (V)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {g : ℕ} (b : Batch)

def first16 : Early (fusedRole (g := g) b) :=
  (shared (r := b.rows16) (d := 18) (n := 17) (t := 16) (g := b.pred)).pull
    (fun z : Fused b g => (z.pool,z.shared))

def first17 : Early (prefixRole (g := g) b) :=
  (shared (r := b.rows17) (d := 18) (n := 17) (t := 16) (g := b.pred)).pull
    (fun z : Prefixed b g => (z.pool,z.shared))

def firstKey : Early (keyRole (g := g) b) := by
  let challenge := input (bs := keyBill) (r := b.keyRows)
  let u := shared (r := b.keyRows) (d := 11) (n := 7) (t := 13) (g := b.pred)
  refine pair ?_ (u.pull (fun z : Switching b g => (z.pool,z.shared)))
  refine Guide.sequence b.gates (fun z : Switching b g => fun i =>
    (HayateEquality.component (bs := keyBill) z.pool (fun _ : Unit => HayateEquality.Track.full 8)
      (fun _ => z.input i)).play) ?_
  intro i
  exact challenge.pull (fun z : Switching b g => (z.pool,z.input i))

abbrev MainInput (P : Type) (e : ℕ) := (P × HayateProducts.Result 17) × Output 17 (20+e)
abbrev KeyInput (b : Batch) (g : ℕ) :=
  (Switching b g × KeyOut b.gates) × Output 12 (10+b.bits)

def last16 : Late (fusedRole (g := g) b) := by
  refine Guide.sequence b.gates (fun z : MainInput (Fused b g) b.bits => fun i =>
    ((HayateEquality.component (bs := mainBill b.rows16) z.1.1.pool HayateNative.accTrack
       (z.1.1.gates i).residual).thenDo (fun _ => (z.1.1.gates i).mono.part z.1.1.pool)).play) ?_
  intro i
  exact (fused (bs := mainBill b.rows16) (r := b.rows16)).pull
    (fun z : MainInput (Fused b g) b.bits => (z.1.1.pool,z.1.1.gates i))

def last17 : Late (prefixRole (g := g) b) :=
  (prefixed (bs := mainBill b.rows17) (r := b.rows17) (k := b.gates) (e := b.bits)).pull
    (fun z : MainInput (Prefixed b g) b.bits => (z.1.1.pool,z.1.1.extra))

def lastKey : Late (keyRole (g := g) b) := by
  refine Guide.sequence b.gates (fun z : KeyInput b g => fun i =>
    ((z.1.1.extracts i).part (bs := keyBill) z.1.1.pool).play) ?_
  intro i
  exact (product (bs := keyBill) (r := b.keyRows) (d := 11) (n := 7)).pull
    (fun z : KeyInput b g => (z.1.1.pool,z.1.1.extracts i))

def start16 : Early (HayateSingle.fused (g := g)) :=
  (plain (bs := mainBill 162) (r := 162) (d := 18) (n := 17) (t := 16)).pull
    (fun z : HayateSingle.Fused g => (z.pool,z.product))

def start17 : Early (HayateSingle.prefixed (g := g)) :=
  (plain (bs := mainBill 156) (r := 156) (d := 18) (n := 17) (t := 16)).pull
    (fun z : HayateSingle.Prefixed g => (z.pool,z.product))

def startKey : Early (HayateSingle.switching (g := g)) :=
  pair ((input (bs := keyBill) (r := 39)).pull
      (fun z : HayateSingle.Switching g => (z.pool,z.input)))
    ((plain (bs := keyBill) (r := 39) (d := 11) (n := 7) (t := 13)).pull
      (fun z : HayateSingle.Switching g => (z.pool,z.product)))

abbrev SingleInput (P : Type) := (P × HayateSingle.mainX) × Output 17 20

def end16 : Late (HayateSingle.fused (g := g)) :=
  (fused (bs := mainBill 162) (r := 162)).pull
    (fun z : SingleInput (HayateSingle.Fused g) => (z.1.1.pool,z.1.1.gate))

def end17 : Late (HayateSingle.prefixed (g := g)) :=
  (prefixed (bs := mainBill 156) (r := 156) (k := 1) (e := 0)).pull
    (fun z : SingleInput (HayateSingle.Prefixed g) => (z.1.1.pool,z.1.1.gate))

def endKey : Late (HayateSingle.switching (g := g)) :=
  (product (bs := keyBill) (r := 39) (d := 11) (n := 7)).pull
    (fun z : (HayateSingle.Switching g × HayateSingle.keyX) × Output 12 10 =>
      (z.1.1.pool,z.1.1.extract))

end
end FormalProof4FHE.HasteBoots.HayateNativePrefix
