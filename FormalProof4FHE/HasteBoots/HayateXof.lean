module
public import FormalProof4FHE.HasteBoots.HayateMixed
public import FormalProof4FHE.HasteBoots.HayateLogTransfer

@[expose] public section
/-!
# A single random function with a full response at every input

An arbitrary coherent query may mix the two input classes. One
query of the joint function takes exactly one layer of the
two-function experiment. The comparison preserves the whole
output distribution after discarding the auxiliary register.
-/
namespace FormalProof4FHE.HasteBoots.HayateXof

open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateAverage (mean)
open HayateRandomTape (Table Tail join)
open HayateMixed (Registers Space gate exchange)
open HayateWave (Wave amp cut mass)
open HayateWorkspace (attach relabel compose extend)
open HayateTwoOracles (Op Program)
open HayatePurification (Hash)
open HayateChallenge (response)
open Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21500

structure Circuit (D X B : Type) [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] where
  init : Wave (Registers D X B)
  small : amp init ≤ 1
  step : ℕ → Op (Registers D X B)

abbrev Event (D X B : Type) := Table D X → Registers D X B → Prop

variable {D X B : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] (a : Circuit D X B) (u : Table D X)

def run : ℕ → Wave (Registers D X B)
  | 0 => a.init
  | j+1 => (a.step j).matrix *ᵥ (run j ∘ (response u).symm)

def probability (q : ℕ) (e : Event D X B) :=
  mean fun F => mass (cut (e F) (run a F q))

variable [Nonempty D] [Nonempty X] (y : X → Tail)

def simulate : Program D Tape X (Registers D X B) where
  init := attach (X × Digest) a.init
  small := (HayateWorkspace.norm _ _).le.trans a.small
  gate _ := gate y
  before _ := relabel (exchange D X B)
  after j := compose (extend _ (a.step j)) (relabel (exchange D X B))

theorem exact (f : D → Tape) (h : Hash X) (q : ℕ) :
    (simulate a y).run f h q = attach (X × Digest) (run a (join f h y) q) := by
  induction q with
  | zero => rfl
  | succ j ih =>
    rw [Program.run,ih,run,Program.first]
    let v := run a (join f h y) j
    let e := exchange D X B
    change (compose (extend _ (a.step j)) (relabel e)).matrix *ᵥ
      HayateTableQuery.ask h ((relabel e).matrix *ᵥ
        (attach (X × Digest) v ∘ ((gate y).act f).symm)) = _
    rw [HayateWorkspace.comp,HayateWorkspace.move,HayateWorkspace.move,
      HayateMixed.answer,HayateWorkspace.apply]

def lift (e : Event D X B) (f : D → Tape) (h : Hash X) (z : Space D X B) :=
  e (join f h y) z.2

theorem measured (q : ℕ) (e : Event D X B) :
    HayateLogTransfer.chance (simulate a y) q (lift y e) =
      mean fun f => mean fun h => mass (cut (e (join f h y)) (run a (join f h y) q)) := by
  unfold HayateLogTransfer.chance
  refine congrArg mean (funext fun f => congrArg mean (funext fun h => ?_))
  rw [exact]
  exact HayateWorkspace.event _ _ _

theorem transfer (q : ℕ) (e : Event D X B) {b : ℝ}
    (h : ∀ t, HayateLogTransfer.chance (simulate a t) q (lift t e) ≤ b) :
    probability a q e ≤ b := by
  refine HayateRandomTape.bound (D := D) (X := X) (fun F => mass (cut (e F) (run a F q))) ?_
  intro t
  exact (measured a t q e).symm.le.trans (h t)

end
end FormalProof4FHE.HasteBoots.HayateXof
