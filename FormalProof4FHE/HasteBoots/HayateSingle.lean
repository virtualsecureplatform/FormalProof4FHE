module
public import FormalProof4FHE.HasteBoots.HayateSecurity

@[expose] public section
/-!
# Single-gate execution with no cross-gate draw

Both protocols skip the vector of six taus when K = 1. They check
one unfolded Hadamard relation per role. No dummy challenges are
supplied to emulate a larger batch.
-/
namespace FormalProof4FHE.HasteBoots.HayateSingle

open HayateAtomic (V)
open HayateBundles (Tuple)
open HayateCubic (Pool)
open HayateHadamard (Data Input Factor shape)
open HayateNative (Backend FusedGate Product Prefix accTrack)
open HayateStage (mainBill keyBill)
open HayateRole (Role calls)
open HayateComponent (Component)
open HayateEquality (Track)
open HayateCircuit (Reading Claim)
open HayateVerifier (Format)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

variable {r d n t g : ℕ} {bs : List Bool}

structure Plain (r d n t : ℕ) where
  data : Data r d n t 0
  proof : HayateZero.Proof (shape t) n
  values : Factor t → V

def sole : Factor t → Input t 0 := Sum.elim (fun i => .inl (i,0)) Sum.inr

def part (p : Pool (Tuple r)) (a : Plain r d n t) :
    Component p d bs (HayateZero.Result n) (List.replicate (n+2) false) :=
  Component.zero p (shape t) a.proof (fun i => a.data.tables (sole i)) a.values

theorem plain {p : Pool (Tuple r)} {a : Plain r d n t} {x : HayateZero.Result n} {u : Tuple r}
    (h : (part (bs := bs) p a).holds x u) : a.data.valid u := by
  intro i c l
  have first : i = 0 := Fin.ext (by simp)
  rw [first]
  apply sub_eq_zero.mp
  exact (HayateHadamard.expression (t := t) (fun j => a.data.original u (sole j) c l)).symm.trans
    (h c l)

abbrev mainEarly := List.replicate 19 false
abbrev fusedLate := List.replicate 18 false ++ List.replicate 19 false
abbrev prefixLate := List.replicate 19 false ++ List.replicate 8 false
abbrev keyEarly := List.replicate 8 false ++ List.replicate 9 false
abbrev keyLate := List.replicate 9 false

abbrev mainX := HayateZero.Result 17
abbrev fusedY := (Fin 18 → V) × HayateZero.Result 17
abbrev prefixY := HayateZero.Result 17 × (Fin 8 → V)
abbrev keyX := (Fin 8 → V) × HayateZero.Result 7
abbrev keyY := HayateZero.Result 7

structure Fused (g : ℕ) where
  pool : Pool (Tuple 162)
  product : Plain 162 18 17 16
  gate : FusedGate 162
  backend : Backend 162 18 g 17 20 pool (mainBill 162) mainX fusedY (HayateStack.roundOuter 0)

structure Prefixed (g : ℕ) where
  pool : Pool (Tuple 156)
  product : Plain 156 18 17 16
  gate : Prefix 156 1 0
  backend : Backend 156 18 g 17 20 pool (mainBill 156) mainX prefixY (HayateStack.roundOuter 0)

structure Switching (g : ℕ) where
  pool : Pool (Tuple 39)
  input : HayateMatrix.Source 39 11 (Track.full 8).vars
  product : Plain 39 11 7 13
  extract : Product 39 11 7
  backend : Backend 39 11 g 12 10 pool keyBill keyX keyY (HayateStack.switching 0)

def fused (a : Fused g) :
    Role 162 18 g 17 20 (mainBill 162) mainX fusedY mainEarly fusedLate :=
  ⟨a.pool,part a.pool a.product,a.backend.registry,fun _ _ =>
    (HayateEquality.component a.pool accTrack a.gate.residual).thenDo fun _ =>
      a.gate.mono.part a.pool,a.backend.view,a.backend.same⟩

def prefixed (a : Prefixed g) :
    Role 156 18 g 17 20 (mainBill 156) mainX prefixY mainEarly prefixLate :=
  ⟨a.pool,part a.pool a.product,a.backend.registry,fun _ _ =>
    (a.gate.mono.part a.pool).thenDo fun _ =>
      HayateEquality.component a.pool (fun _ : Fin 1 => Track.full 8) a.gate.finalSum,
    a.backend.view,a.backend.same⟩

def switching (a : Switching g) : Role 39 11 g 12 10 keyBill keyX keyY keyEarly keyLate :=
  ⟨a.pool,(HayateEquality.component a.pool (fun _ : Unit => Track.full 8)
    (fun _ => a.input)).thenDo (fun _ => part a.pool a.product),a.backend.registry,
    fun _ _ => a.extract.part a.pool,a.backend.view,a.backend.same⟩

def main16 : Reading (fused (g := g)) (@Claim.main 1) where
  registered a x c := ∀ u ∈ a.pool.list, ∀ i, HayateRotation.FusedMap a.product.data
    (a.backend.registry x).data a.gate u i (c.statement.gate i) (c.handoff i)
  recover := by
    rintro a z c h ⟨u,mem,hm,hs,hl,_⟩ i
    have hd := plain (bs := mainBill 162) (a := a.product) (p := a.pool) (x := z.x) (u := u) hm
    exact HayateRotation.fused (h u mem i) hd hs hl.1 hl.2

def main17 : Reading (prefixed (g := g)) (@Claim.main 1) where
  registered a x c := ∀ u ∈ a.pool.list, ∀ i, HayateRotation.PrefixMap a.product.data
    (a.backend.registry x).data a.gate.mono (a.gate.finalSum i) u i (c.statement.gate i) (c.handoff i)
  recover := by
    rintro a z c h ⟨u,mem,hm,hs,hl,_⟩ i
    have hd := plain (bs := mainBill 156) (a := a.product) (p := a.pool) (x := z.x) (u := u) hm
    exact HayateRotation.prefixed (h u mem i) hd hs hl.1 (hl.2 i)

def key : Reading (switching (g := g)) (@Claim.key 1) where
  registered a x c := ∀ u ∈ a.pool.list, ∀ i, HayateSwitch.Registered a.product.data
    (a.backend.registry x).data a.input a.extract u i (c.statement.gate i) (c.handoff i) (c.outputs i)
  recover := by
    rintro a z c h ⟨u,mem,hm,hs,hl,_⟩ i
    have hd := plain (bs := keyBill) (a := a.product) (p := a.pool) (x := z.x.2) (u := u) hm.2
    exact HayateSwitch.recover (h u mem i) hd hs (hm.1 ()) hl

def f16 := calls 17 20 18 (mainBill 162) mainEarly fusedLate
def f17 := calls 17 20 18 (mainBill 156) mainEarly prefixLate
def ks := calls 12 10 11 keyBill keyEarly keyLate

theorem counts :
    f16.length + ks.length + 8 = 713 ∧ f17.length + ks.length + 8 = 697 ∧
    f16.count true = 5 ∧ f17.count true = 5 ∧ ks.count true = 5 := by
  have a := HayateStage.counts 162
  have b := HayateStage.counts 156
  have m := HayateGkr.count 17 20
  have s := HayateGkr.count 12 10
  simp only [f16,f17,ks,calls,mainEarly,fusedLate,prefixLate,keyEarly,keyLate,
    List.length_append,List.count_append,a.1,a.2.1,b.1,b.2.1,a.2.2.1,a.2.2.2,
    m.2,s.2,List.length_replicate,List.count_replicate]
  norm_num
  omega

theorem price : Format.Cost f16 133 ∧ Format.Cost f17 133 ∧ Format.Cost ks 133 := by
  obtain ⟨n16,n17,c16,c17,ck⟩ := counts
  have small (xs : List Bool) (s : xs.length ≤ 713) (w : xs.count true = 5) :
      Format.Cost xs 133 := by
    rw [Format.cost,w]
    have le : (xs.length : ℝ) ≤ 713 := by exact_mod_cast s
    exact (add_le_add (mul_le_mul_of_nonneg_right le (by positivity)) le_rfl).trans (by norm_num)
  exact ⟨small _ (by omega) c16,small _ (by omega) c17,small _ (by omega) ck⟩

open Quantum HayateSecurity
open HayateArgument (Channel)
open HayateProfiles (Tape)
variable {D Z U : Type} {W : QReg → Type} {h : ℕ}

def one16 (a : Channel D Z W (fused (g := g))) (b : Channel D U W (switching (g := h))) :=
  pair (check a main16) (check b key)

def one17 (a : Channel D Z W (prefixed (g := g))) (b : Channel D U W (switching (g := h))) :=
  pair (check a main17) (check b key)

variable [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64)

include hq hQ qt qt'

theorem protocol16 (a : Channel D Z W (fused (g := g))) (b : Channel D U W (switching (g := h))) :
    Sound I adv ρ (one16 a b) :=
  coupled I adv ρ (role I adv ρ hq hQ qt qt' a main16 price.1)
    (role I adv ρ hq hQ qt qt' b key price.2.2)

theorem protocol17 (a : Channel D Z W (prefixed (g := g))) (b : Channel D U W (switching (g := h))) :
    Sound I adv ρ (one17 a b) :=
  coupled I adv ρ (role I adv ρ hq hQ qt qt' a main17 price.2.1)
    (role I adv ρ hq hQ qt qt' b key price.2.2)

end
end FormalProof4FHE.HasteBoots.HayateSingle
