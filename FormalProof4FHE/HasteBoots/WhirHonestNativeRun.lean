module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSeed
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSample

@[expose] public section
/-! Generate the public instance once, then use the fixed instance for direct and checked soundness. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeRun
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativePublic (Trusted Binding)
open WhirHonestNativeSeed (Recipe setup ready shape settings same item route)
open WhirHonestNativeSample (available failure publicPlan)
open WhirHonestNativeDirect (Instance construct verifier accepts)
open WhirHonestNativeFreeze (Witness specialize)
open WhirHonestCompleteCollect (sampled picked)
open WhirHonestLayout (standalone)
open WhirHonestStreamProfile (profile)
open WhirHonestDecoderPublic (parse)
open WhirHonestHeader (Header)
open WhirPbsRows (Ciphertext)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirGoldFour (K)
open OracleProgram (Program)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe)
local notation "R" => setup t x y v
local notation "ok" => ready t x y v
local notation "P" => publicPlan R ok t x y

theorem calibrated : WhirHonestCompleteJoint.Range P R ok standalone :=
  WhirHonestNativeSample.setup R ok t x y (item t x y v) route (shape t x y v)
    (by simp) (same t x y v)

theorem preprocessing : law {w | ¬ sampled R ok w} ≤ 1 / 2^128 :=
  failure R ok P (calibrated t x y v)

structure Output (t : Trusted) (x y : Ciphertext 728) where
  c : Case
  a : Memory
  i : Instance t x y c a
  fuel : c.fuel = 9
  dim : c.k = 11
  budget : c.n = 2^22

variable (w : World)
local notation "U" => picked R ok w

def package {S R' : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R' q g)
    (l : WhirHonestLayout.Layout) (u : WhirFixedAssignment.Fixed)
    (j : WhirHonestQuerySchedule.Job u)
    (eq : u.claim = WhirHonestNativeDirect.request t x y u.base u.aux)
    (fuel : u.base.fuel = 9) (dim : u.base.k = 11) (n : u.base.n = 2^22)
    (seed : Witness (WhirHonestQuerySelector.installed aux l u w j)) : Output t x y :=
  let f := WhirHonestQuerySelector.installed aux l u w j
  ⟨(specialize f seed.parent).base,f.aux,construct t x y f seed eq,fuel,dim,n⟩

def generate (seed : Witness U) : Output t x y :=
  package t x y w (R).advice.aux (R).layout
    (WhirHonestQueryInputs.fixed (WhirHonestCompleteCollect.base R ok))
    (WhirHonestCompleteIssue.job R ok w) rfl v.fuel v.dim v.budget seed

theorem sampledOutput (hit : sampled R ok w) : Nonempty (Output t x y) := by
  obtain ⟨seed⟩ := WhirHonestNativeSample.produce R ok w (settings t x y v) hit
  exact ⟨generate t x y v w seed⟩

def prepare : Output t x y :=
  let seed := available R ok P (calibrated t x y v) (settings t x y v)
  generate t x y v seed.choose (Classical.choice seed.choose_spec.2)

local notation "o" => prepare t x y v
abbrev publicVerifier := verifier t x y (o).c (o).a (o).i

theorem completeness (b : Binding) (h : Header) (f : ℕ → K) :
    law {u | ¬ accepts t x y (o).c (o).a (o).i b h f u} ≤ 1 / 2^128 :=
  WhirHonestNativeDirect.completeness t x y (o).c (o).a (o).i b h f (o).fuel (o).dim

theorem direct (q : Program (WhirHonestParentSubmission.Submission (profile (o).c))) :
    law (WhirHonestParentSubmission.forged (profile (o).c) (parse (publicVerifier t x y v)) 9 q) ≤ 1 / 2^80 := by
  have := WhirHonestNativeDirect.sound t x y (o).c (o).a (o).i (o).budget q
  rwa [(o).fuel] at this

theorem checked {X : Type} (q : Program X) (submit : X → WhirHonestStreamDesign.Request) :
    law (WhirHonestParentChecked.forged (profile (o).c) (parse (publicVerifier t x y v)) 9 q submit) ≤ 1 / 2^80 := by
  have := WhirHonestNativeDirect.checked t x y (o).c (o).a (o).i (o).budget q submit
  rwa [(o).fuel] at this

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeRun
