module
public import FormalProof4FHE.HasteBoots.WhirMultiAverage
public import FormalProof4FHE.HasteBoots.WhirMultiHonest
public import FormalProof4FHE.HasteBoots.WhirMultiNative

@[expose] public section
/-! Simultaneous honest execution on one tape with reusable key digests. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiComplete
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestNativeVeil (Tail)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirMultiRegistration (register Public visible install)
open WhirMultiNative (good)
open WhirMultiHonest (Choice rejected adaptive)
open WhirMultiDomains (tapes)
open WhirMultiAverage (mix setup family)
open OracleProgram (Program)
open scoped Classical
noncomputable section

structure Job where
  x : Ciphertext 728
  y : Ciphertext 728
  mem : Memory
  first : Memory
  second : Memory
  m : ℕ → K
  tail : Tail
  u : Blinding 25

variable (t : Trusted) (c : Context) (j : Job)

def registration := register t j.x j.y c.lc c.rc

/-- Only the source commitments vary across inputs. -/
theorem sameKey (k : Job) (z : World) :
    install t (registration t c j z) = install t (registration t c k z) := by
  simp only [install,registration,register]

def loss (p : Public) (select : Program Choice) : Set World :=
  if h : good t j.x j.y p then
    {w | rejected (install t p) j.x j.y p.2.2.1 p.2.2.2 c j.mem j.first j.second
      j.m j.tail j.u h select w}
  else ∅

theorem online (p : Public) (select : Program Choice) :
    law (loss t c j p select) ≤ 1 / 2^128 := by
  unfold loss
  split
  · exact adaptive ..
  · rw [measure_empty];exact zero_le

variable {N R : ℕ} (jobs : Fin N → Job)

abbrev Registry (N : ℕ) := Fin N → Public
def registered (z : World) : Registry N := fun i => registration t c (jobs i) z
def invalid (z : World) := ∃ i, ¬ good t (jobs i).x (jobs i).y (registered t c jobs z i)

theorem preprocessing :
    law {w | invalid t c jobs (tapes w).1} ≤ (N : ENNReal) * (1 / 2^460) := by
  apply (setup {z | invalid t c jobs z}).trans
  exact family N (fun i => {z | ¬ good t (jobs i).x (jobs i).y (registered t c jobs z i)})
    _ fun i => WhirHonestNativeRootRisk.bound t (jobs i).x (jobs i).y c.lc c.rc

variable (plan : Registry N → Fin R → Fin N → Program Choice)

def missing (p : Registry N) (w : World) :=
  ∃ r i, w ∈ loss t c (jobs i) (p i) (plan p r i)

theorem simultaneous :
    law {w | invalid t c jobs (tapes w).1 ∨
      missing t c jobs plan (registered t c jobs (tapes w).1) (tapes w).2} ≤
      (N : ENNReal) * (1 / 2^460) + R * ((N : ENNReal) * (1 / 2^128)) := by
  refine (measure_union_le {w | invalid t c jobs (tapes w).1}
    {w | missing t c jobs plan (registered t c jobs (tapes w).1) (tapes w).2}).trans
      (add_le_add (preprocessing t c jobs) ?_)
  apply mix (registered t c jobs) (WhirMultiObserve.array fun i =>
    visible t (jobs i).x (jobs i).y c.lc c.rc) (fun p => {w | missing t c jobs plan p w})
  intro p
  exact family R (fun r => {w | ∃ i, w ∈ loss t c (jobs i) (p i) (plan p r i)})
    _ fun r => family N (fun i => loss t c (jobs i) (p i) (plan p r i))
      _ fun i => online ..

end
end FormalProof4FHE.HasteBoots.WhirMultiComplete
