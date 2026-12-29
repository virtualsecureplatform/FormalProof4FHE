module
public import FormalProof4FHE.HasteBoots.HayateAuthenticated

@[expose] public section
/-!
# Extracting the first table check from a compact packet

The descriptor check used for public rows is already made at the
first opening. No extra challenge or multiproof is required for it.
-/
namespace FormalProof4FHE.HasteBoots.HayateFrontCheck

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateCandidates (Row)
open HayateScript (Script)
open HayateStage (Stage)
open HayateVerification (Check)
open HayateMultiproof (Opening)
open HayateAuthenticated (Main Key)
open WhirMultiProof (Cache)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {A : Type} {r d b k t g : ℕ} {bs cs : List Bool} {loss : Cache → Prop}
    {prof : Protocol16BlowupProfile} {s : Script Prop bs}

def Has (test : Cache → List ℕ → Prop) (u : Check s loss) :=
  ∀ old l, u.verify old l → ∃ ix, test old ix

theorem step {test : Cache → List ℕ → Prop} {x : Script A bs}
    {f : A → Script Prop cs} {u : ∀ z, Check (f z) loss}
    (h : ∀ z, Has test (u z)) : Has test (Check.bind x u) :=
  fun _ _ ok => h _ _ _ ok

theorem stage {test : Cache → List ℕ → Prop} {p : Stage d r bs}
    {v : ∀ w z, Check (p.opening.program w z) loss}
    (h : ∀ w z, Has test (v w z)) : Has test (Check.stage p v) := by
  intro old l ok
  exact h _ _ _ _ ok.2

theorem next {f : HayateWhir.Frame b k d t} {a : HayateBlocks.Access b k}
    {w : a.frozen = f.word} {y : K} {r : HayateWhirScript.Proof d bs}
    {v : Opening r} {c : HayateSumcheck.Claim} :
    Has a.check (Check.opening (.next f y a w v) c) := by
  intro old l ok
  change (Opening.next f y a w v).verify old c l at ok
  rw [Opening.verify] at ok
  exact ⟨_,ok.1⟩

theorem main (m : Main prof r) : Has m.blocks.check m.check := by
  apply stage
  intro w z
  apply step
  intro x
  apply step
  intro x'
  apply step
  intro coins
  apply next

theorem key (v : Key prof g) (small : g ≤ 1024) : Has v.blocks.check (v.check small) := by
  apply stage
  intro w z
  apply step
  intro x
  apply next

end
end FormalProof4FHE.HasteBoots.HayateFrontCheck
