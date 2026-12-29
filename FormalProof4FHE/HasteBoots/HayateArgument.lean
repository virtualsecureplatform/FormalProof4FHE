module
public import FormalProof4FHE.HasteBoots.HayateNative

@[expose] public section
/-!
# Two complete challenge schedules under one quantum oracle

An adversary outputs a submission at a quantum leaf. A role starts
from data independent of its own oracle slots, but the switching
submission can use the main transcript. The premise on labels says
that a reached address determines its local exceptional set before
the response. The prover never supplies random challenges as part
of the proof.

The conclusion is simultaneous recovery for the relations in
HayateNative, on the registered words and public linear maps. It
does not assert a Rust serialization theorem, Merkle extraction, or
that the recovered relations imply correctness of a PBS circuit.
-/
namespace FormalProof4FHE.HasteBoots.HayateArgument

open HayateProfiles (Tape)
open HayateRole (Role Result calls)
open HayateNative
open HayateVerifier (Format)
open HayateReplay (split_success)
open HayateFiatShamir (success)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

variable {D P X Y Z : Type} {W : QReg → Type}
    {r d g j n : ℕ} {bs xs ys : List Bool}

structure Channel (D Z : Type) (W : QReg → Type)
    (v : P → Role r d g j n bs X Y xs ys) where
  label : Fin (calls j n d bs xs ys).length → P → List Tape → Z
  fixed : ∀ (i : Fin (calls j n d bs xs ys).length) (p q : P) (a b : List Tape),
    a.length = i.val → b.length = i.val → label i p a = label i q b →
    ((v p).play.current a).bad = ((v q).play.current b).bad
  embed : Fin (calls j n d bs xs ys).length × Z → D
  inj : Function.Injective embed
  submit : (D → Tape) → (Σ B, W B) → P
  stable : ∀ f h, (∀ z, z ∉ Set.range embed → f z = h z) → submit f = submit h

namespace Channel
variable {v : P → Role r d g j n bs X Y xs ys} (c : Channel D Z W v)

def format : Format P (Result X Y j n) Z (calls j n d bs xs ys) :=
  ⟨fun p => (v p).play,c.label,c.fixed⟩

def missed (f : D → Tape) (leaf : Σ B, W B) :=
  let p := c.submit f leaf
  let res := c.format.result c.embed f p
  (v p).accepts res ∧ (v p).linked res ∧ ¬ (v p).valid res

theorem bound [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (cap : Format.Cost (calls j n d bs xs ys) 133) :
    success I adv ρ c.missed ≤ ENNReal.ofReal (1/(2:ℝ)^133) :=
  c.format.priced c.embed c.inj c.submit c.stable I adv ρ hq hQ qt qt' cap
    (fun p a => (v p).accepts a ∧ (v p).linked a ∧ ¬ (v p).valid a)
    (fun p _ a safe hr => (v p).safe_loss a safe hr)

end Channel

variable {U R S : Type} {r' d' g' j' n' : ℕ} {bs' xs' ys' : List Bool}
    [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64)

include hq hQ qt qt'

theorem both {P' : Type} {v : P → Role r d g j n bs X Y xs ys}
    {w : P' → Role r' d' g' j' n' bs' R S xs' ys'}
    (main : Channel D Z W v) (key : Channel D U W w)
    (cm : Format.Cost (calls j n d bs xs ys) 133)
    (ck : Format.Cost (calls j' n' d' bs' xs' ys') 133) :
    success I adv ρ (fun f leaf => main.missed f leaf ∨ key.missed f leaf) ≤
      ENNReal.ofReal (1/(2:ℝ)^132) := by
  refine (split_success I adv ρ _ main.missed key.missed (fun _ _ h => h)).trans ?_
  refine le_trans (add_le_add (main.bound I adv ρ hq hQ qt qt' cm)
    (key.bound I adv ρ hq hQ qt qt' ck)) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem protocol16 (b : Batch)
    (main : Channel D Z W (fusedRole (g := g) b))
    (key : Channel D U W (keyRole (g := g') b)) :
    success I adv ρ (fun f leaf => main.missed f leaf ∨ key.missed f leaf) ≤
      ENNReal.ofReal (1/(2:ℝ)^132) :=
  both I adv ρ hq hQ qt qt' main key (budget b).1 (budget b).2.2

theorem protocol17 (b : Batch)
    (main : Channel D Z W (prefixRole (g := g) b))
    (key : Channel D U W (keyRole (g := g') b)) :
    success I adv ρ (fun f leaf => main.missed f leaf ∨ key.missed f leaf) ≤
      ENNReal.ofReal (1/(2:ℝ)^132) :=
  both I adv ρ hq hQ qt qt' main key (budget b).2.1 (budget b).2.2

end
end FormalProof4FHE.HasteBoots.HayateArgument
