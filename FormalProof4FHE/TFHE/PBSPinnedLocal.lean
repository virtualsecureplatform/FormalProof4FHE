module
public import FormalProof4FHE.TFHE.PBSPinnedPair
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pinned
open Triple.Dormant Nibble
open Merge (Frame)
open Response (attach)
open Hybrid (Registers required chance localEvent)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool)
variable (f : Registers) (os : List Op) (o : Op)
variable {ι : Type} (P : ι → ℕ) (C : Cells)
open scoped Classical
local notation "v" => logic (Hybrid.source bits) os

def parents (b : Book) :=
  earlier P b os.length o.1 ∧ earlier P b os.length o.2

def passes (b : Book) :=
  enabled P os.length o b ∧ parents os o P b

def trouble (g : Registers) (z : Frame) :=
  let c := Hybrid.query g o
  ¬active c ∨ (ActiveKey (secret k.1) ∧ active c ∧
    Aggregate.close (secret k.1) (required d os o.1) (g o.1) (v o.1) ∧
    Aggregate.close (secret k.1) (required d os o.2) (g o.2) (v o.2) ∧
    ¬ Aggregate.close (secret k.1) d (Hybrid.ciphertext t k z) (Hybrid.bit v o))

def incident (b : Book) (V : SwitchMasks) :=
  passes os o P b ∧ trouble t d k bits os o b.regs (frameAt t k o b V)

def target (x : Hybrid.Base n) :=
  Hybrid.multiplier os o * 𝔼 z, 𝔼 y, Hybrid.test t d bits os o z y x

theorem local_eq (b : Book) :
    (𝔼 V, flag (trouble t d k bits os o b.regs (frameAt t k o b V))) =
      chance t d k bits os o (b.regs o.1) (b.regs o.2) := rfl

theorem integrate_at (hc : supported P C) :
    (𝔼 V, flag (incident t d k bits os o P (replay t k f C os V) V)) =
      𝔼 V, let b := replay t k f C os V; flag (passes os o P b) *
        chance t d k bits os o (b.regs o.1) (b.regs o.2) := by
  simp only [incident,pair_flag,passes,mul_assoc]
  have he := frames t k f os o P C hc (fun b z =>
    flag (parents os o P b) * flag (trouble t d k bits os o b.regs z))
  simp only [←Finset.mul_expect,local_eq] at he
  exact he

theorem compare (hc : supported P C) (x : Hybrid.Base n) :
    (𝔼 V, flag (incident t d x.1 bits os o P (replay t x.1 (Hybrid.input bits x) C os V) V)) ≤
      target t d bits os o x := by
  rw [integrate_at t d _ bits _ os o P C hc]
  have hn (a b : Cipher) : 0 ≤ chance t d x.1 bits os o a b :=
    Finset.expect_nonneg fun _ _ => flag_nonneg _
  refine le_trans ?_ (pair t x.1 (Hybrid.input bits x) os P C hc
    (chance t d x.1 bits os o) hn o.1 o.2)
  exact Finset.expect_le_expect fun _ _ =>
    mul_le_mul_of_nonneg_right (monoFlag (fun h => h.2)) (hn _ _)
end Circuit.Pinned
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
