module
public import FormalProof4FHE.HasteBoots.HayateOpeningPrefix
public import FormalProof4FHE.HasteBoots.HayateBatchPrefix

@[expose] public section
/-!
# Data for the native LiftWHIR and plain opening schedules

A packet supplies the actual inputs to the stage constructors. The
guide reads the shape of the sparse request at entry, never the final
row evaluations at that time. Its second part reads the opening
against precisely the vector and weights produced by BatchFold.
-/
namespace FormalProof4FHE.HasteBoots.HayateStagePrefix

open HayateGuide (Guide)
open HayateGoldSix (K)
open HayateBundles (Matrix)
open HayateBatchScript (Batch)
open HayateSparse (Trace)
open HayateOpening (weights)
open HayateOpeningScript (Replies)
open HayateWhirScript (Proof)
open HayateFront (mainTail keyTail)
open HayateStage (Stage mainBill keyBill)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 265000
set_option maxRecDepth 18000

structure Format (d r : ℕ) (bs : List Bool) where
  Packet : Type
  stage : Packet → Stage d r bs
  guide : Guide (fun z => (stage z).verify)

structure Size where
  stages : ℕ
  terms : ℕ
  queries : ℕ
  width : ℕ

abbrev Size.Sparse (u : Size) (d r : ℕ) :=
  Batch d u.stages u.terms r u.queries u.width

structure Main (prof : Protocol16BlowupProfile) (r : ℕ) (u : Size) where
  ys : Matrix (HayatePcs.mainSize prof) r
  batch : u.Sparse 18 r
  replies : Replies r
  y : K
  rest : Proof 18 mainTail

structure Key (prof : Protocol16BlowupProfile) (g : ℕ) (u : Size) where
  ys : Matrix (HayateKey.size prof) (26*g+13)
  batch : u.Sparse 11 (26*g+13)
  y : K
  rest : Proof 11 keyTail

variable (prof : Protocol16BlowupProfile) {r g : ℕ}

def Main.stage {u : Size} (z : Main prof r u) :=
  HayateStage.main prof z.ys z.batch z.replies z.y z.rest

def Key.stage {u : Size} (small : g ≤ 1024) (z : Key prof g u) :=
  HayateStage.key prof small z.ys z.batch z.y z.rest

abbrev Main.Input (prof : Protocol16BlowupProfile) (r : ℕ) (u : Size) :=
  Main prof r u × Trace 18 u.stages u.terms r u.queries u.width

def Main.read (u : Size) (z : Main.Input prof r u) : HayateOpeningPrefix.Lift prof r :=
  ⟨⟨z.1.ys,weights z.2.finalState.xs,z.2.opened⟩,z.1.replies,z.1.y,z.1.rest⟩

def Main.front (u : Size) : Guide (fun z : Main prof r u =>
    z.batch.program (HayatePcs.mainCode prof) z.ys) :=
  HayateBatchPrefix.guide.pull (fun z : Main prof r u => (HayatePcs.mainCode prof,z.ys,z.batch))

def Main.back (u : Size) : Guide (fun z : Main.Input prof r u =>
    (z.1.stage prof).opening.program (weights z.2.finalState.xs) z.2.opened) := by
  have h := (HayateOpeningPrefix.rotation (r := r) prof).pull (Main.read prof u)
  simpa only [Main.stage,HayateStage.main,Main.read] using h

def Main.guide (u : Size) : Guide (fun z : Main prof r u => (z.stage prof).verify) :=
  (Main.front (r := r) prof u).bind _
    ((Main.back (r := r) prof u).map (B := Prop) (fun z ok => z.2.finalState.check ∧ ok))

def Key.guide (small : g ≤ 1024) (u : Size) :
    Guide (fun z : Key prof g u => (z.stage prof small).verify) := by
  simp only [Stage.verify,Key.stage,HayateStage.key,HayateStage.calls]
  let f := HayateBatchPrefix.guide.pull (fun z : Key prof g u =>
    (HayateKey.code prof,z.ys,z.batch))
  let h := (HayateOpeningPrefix.switching prof small).pull
    (fun z : Key prof g u × Trace 11 u.stages u.terms (26*g+13) u.queries u.width =>
      ⟨⟨z.1.ys,weights z.2.finalState.xs,z.2.opened⟩,z.1.y,z.1.rest⟩)
  refine f.bind _ ?_
  have done := h.map (B := Prop) (fun z ok => z.2.finalState.check ∧ ok)
  simpa only [keyBill] using done

def main (r : ℕ) : Format 18 r (mainBill r) where
  Packet := Σ u, Main prof r u
  stage z := z.2.stage prof
  guide := Guide.family (B := Main prof r) (fun _ z => (z.stage prof).verify) (Main.guide prof)

def key (small : g ≤ 1024) : Format 11 (26*g+13) keyBill where
  Packet := Σ u, Key prof g u
  stage z := z.2.stage prof small
  guide := Guide.family (B := Key prof g) (fun _ z => (z.stage prof small).verify)
    (Key.guide prof small)

end
end FormalProof4FHE.HasteBoots.HayateStagePrefix
