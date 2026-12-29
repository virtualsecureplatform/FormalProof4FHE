module
public import FormalProof4FHE.HasteBoots.HayateStage

@[expose] public section
/-!
# Joint quantum bound for the two ordered PCS verifiers

The adversary submits a proof at a quantum leaf. Its two openings
can start with different transcripts. The second initial state may
depend on the entire first phase, including its challenge responses.
The only stability requirement is independence of each initial state
from the oracle addresses reserved for its own phase.

The conclusion is list recovery on authenticated received words. A
channel describes how the corresponding tagged inputs determine the
local events. Neither authentication nor the encoding of prefixes
as SHAKE inputs is inferred from the digest length.
-/
namespace FormalProof4FHE.HasteBoots.HayateQuantumPcs

open HayateProfiles (Tape)
open HayateStage HayateVerifier HayateScript
open HayateReplay (split_success)
open HayateFiatShamir (success)
open Quantum
open scoped Classical ENNReal
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

variable {D P X : Type} {W : QReg → Type} {d r g : ℕ} {bs : List Bool}

structure Channel (D P X : Type) (W : QReg → Type) (d r : ℕ) (bs : List Bool) where
  stage : P → Stage d r bs
  label : Fin (calls d bs).length → P → List Tape → X
  fixed : ∀ (i : Fin (calls d bs).length) (p q : P) (xs ys : List Tape),
    xs.length = i.val → ys.length = i.val → label i p xs = label i q ys →
    ((stage p).verify.current xs).bad = ((stage q).verify.current ys).bad
  embed : Fin (calls d bs).length × X → D
  inj : Function.Injective embed
  submit : (D → Tape) → (Σ B, W B) → P
  stable : ∀ f g, (∀ x, x ∉ Set.range embed → f x = g x) → submit f = submit g

namespace Channel
variable (v : Channel D P X W d r bs)

def format : Format P Prop X (calls d bs) :=
  ⟨fun p => (v.stage p).verify,v.label,v.fixed⟩

def accept (f : D → Tape) (x : Σ B, W B) :=
  v.format.result v.embed f (v.submit f x)

def valid (f : D → Tape) (x : Σ B, W B) := (v.stage (v.submit f x)).valid

def failed (f : D → Tape) (x : Σ B, W B) := v.accept f x ∧ ¬ v.valid f x

theorem bound [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)
    {q Q bits : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (cap : Format.Cost (calls d bs) bits) :
    success I adv ρ v.failed ≤ ENNReal.ofReal (1 / (2:ℝ)^bits) :=
  v.format.priced v.embed v.inj v.submit v.stable I adv ρ hq hQ qt qt' cap
    (fun p ok => ok ∧ ¬ (v.stage p).valid)
    (fun p _ _ safe run h => h.2 ((v.stage p).recover safe run h.1))

end Channel

theorem price (size : r ≤ 138*1024+192) :
    Format.Cost (calls 18 (mainBill r)) 133 ∧ Format.Cost (calls 11 keyBill) 133 := by
  obtain ⟨m,w,k,u⟩ := counts r
  rw [Format.cost,Format.cost,m,w,k,u]
  have a : ((r+46 : ℕ) : ℝ) ≤ 2^18 := by
    exact_mod_cast (show r+46 ≤ 2^18 by omega)
  exact ⟨le_trans (add_le_add (mul_le_mul_of_nonneg_right a (by positivity)) le_rfl)
    (by norm_num),by norm_num⟩

variable {P' X' : Type} [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)
    (main : Channel D P X W 18 r (mainBill r))
    (key : Channel D P' X' W 11 (26*g+13) keyBill)

theorem both {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (size : r ≤ 138*1024+192) :
    success I adv ρ (fun f x => main.failed f x ∨ key.failed f x) ≤
      ENNReal.ofReal (1 / (2:ℝ)^132) := by
  refine (split_success I adv ρ _ main.failed key.failed (fun _ _ h => h)).trans ?_
  refine le_trans (add_le_add
    (main.bound I adv ρ hq hQ qt qt' (price size).1)
    (key.bound I adv ρ hq hQ qt qt' (price size).2)) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end
end FormalProof4FHE.HasteBoots.HayateQuantumPcs
