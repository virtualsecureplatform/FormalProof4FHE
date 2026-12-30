module
public import FormalProof4FHE.HasteBoots.HayateWideQuery

@[expose] public section
/-! Exact simulation of a single additive random function, including
an event on the actual oracle and the final registers. Each query costs
one joint layer. The auxiliary register is discarded before measurement. -/
namespace FormalProof4FHE.HasteBoots.HayateWide

open NativeRootMessage (Digest)
open HayatePurification (Hash)
open HayateWave (Wave amp mass cut)
open HayateChallenge (Box response)
open HayateSide (Visible)
open HayateTwoOracles (Op Program)
open HayateAverage (mean)
open Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {D X Y T R : Type}


open HayateWorkspace (attach relabel compose extend)

structure Circuit (D X Y R : Type) [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R] where
  init : Wave (Registers D X Y R)
  small : amp init ≤ 1
  step : ℕ → Op (Registers D X Y R)

abbrev Event (D X Y R : Type) := Oracle D X Y → Registers D X Y R → Prop

variable [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R] [AddCommGroup Y]
    (a : Circuit D X Y R) (u : Oracle D X Y)

def run : ℕ → Wave (Registers D X Y R)
  | 0 => a.init
  | j+1 => (a.step j).matrix *ᵥ (run j ∘ (response u).symm)

def probability (q : ℕ) (event : Event D X Y R) :=
  mean fun F => mass (cut (event F) (run a F q))

variable [Nonempty D] [Nonempty X] [AddCommGroup T] (e : Y ≃+ Digest × T) (y : X → T)

def simulate : Program D Y X (Registers D X Y R) where
  init := attach (X × Digest) a.init
  small := (HayateWorkspace.norm _ _).le.trans a.small
  gate _ := gate e y
  before _ := relabel (exchange e D X R)
  after j := compose (extend _ (a.step j)) (relabel (exchange e D X R))

theorem exact (f : D → Y) (h : Hash X) (q : ℕ) :
    (simulate a e y).run f h q = attach (X × Digest) (run a (table e f h y) q) := by
  induction q with
  | zero => rfl
  | succ j ih =>
    rw [Program.run,ih,run,Program.first]
    let v := run a (table e f h y) j
    let w := exchange e D X R
    change (compose (extend _ (a.step j)) (relabel w)).matrix *ᵥ
      HayateTableQuery.ask h ((relabel w).matrix *ᵥ
        (attach (X × Digest) v ∘ ((gate e y).act f).symm)) = _
    rw [HayateWorkspace.comp,HayateWorkspace.move,HayateWorkspace.move,
      answer,HayateWorkspace.apply]

def lift (event : Event D X Y R) (f : D → Y) (h : Hash X) (z : State D X Y R) :=
  event (table e f h y) z.2

theorem measured [Fintype T] (q : ℕ) (event : Event D X Y R) :
    probability a q event =
      mean fun t => HayateLogTransfer.chance (simulate a e t) q (lift e t event) := by
  rw [probability,uniform e]
  refine congrArg mean (funext fun t => ?_)
  unfold HayateLogTransfer.chance
  refine congrArg mean (funext fun f => congrArg mean (funext fun h => ?_))
  rw [exact]
  exact (HayateWorkspace.event _ _ _).symm

end
end FormalProof4FHE.HasteBoots.HayateWide
