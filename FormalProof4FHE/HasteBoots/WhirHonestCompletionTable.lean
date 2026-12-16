module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletionLimit

@[expose] public section
/-! Calibration reads table entries and public dimensions only. It never enumerates digests. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletionTable
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestGateTable (Table Checked inputs design fixedWires dynamicWires staticTest dynamicTest)
open WhirHonestGateInputs (build check)
open WhirHonestGateCover (capacity eligible recipes)
open WhirHonestCompletionLimit (calibrated limit formula)
open WhirHonestQueryInputs (fixed)
open WhirHonestQueryBounds (failure)
open WhirHonestPackageSampler (left right)
open WhirHonestPaddingCandidates (positions)
open WhirHonestEncodedRecipe (recipe)
open WhirHonestFourRoots (Roots budget)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirPbsHonest (Wiring)
open WhirGoldFour (K)
noncomputable section

variable {ι : Type} [Fintype ι] (t : Table ι) (l : Layout)

def initial :=
  WhirHonestJointHistory.limit t.c.fuel (budget l) t.c.br t.c.ks t.c.rl t.c.rr

def candidates :=
  WhirLookupLayout.length t.c.br.keys + WhirLookupLayout.length t.c.ks.keys + 1 +
  ∑ j, ((positions (left (recipe (t.seed j)))).card + (positions (right (recipe (t.seed j)))).card)

def seedRows := decide (∀ j, (decide (∀ i,
  let row := (t.seed j).base.job.layout.plan.template.equations i
  row.gate = [] ∧ row.constant = -WhirOtp.eval t.aux row.aux)) = true)

def total (g : ℕ) :=
  initial t l + budget l + 106517 + (2*t.c.k + 20)*(t.c.fuel+3) + 4*(2^g * 267)

def test (g : ℕ) := decide (0 < t.c.attempts ∧ WhirHonestCheckedRoutes.test t.c = true ∧
  seedRows t = true ∧ 9 ≤ t.c.fuel ∧ initial t l * candidates t ≤ 2^127 ∧
  (g = 17 ∨ g = 18) ∧ (l.width 0).val = 1 ∧ (l.width 3).val = 1 ∧ total t l g ≤ 2^47)

variable (route : Digest → ι) (wires : Digest → Wiring t.c.m t.claim.n)

theorem exactTest (ok : ∀ r, check (design t route wires) r = true) (g : ℕ) :
    calibrated l route t wires ok g = test t l g := by
  apply Bool.eq_iff_iff.mpr
  simp only [calibrated,eligible,Bool.and_eq_true,decide_eq_true_eq,formula,test]
  change ((_ ∧ _ ∧ seedRows t = true ∧ 0 < t.c.fuel ∧
    initial t l * candidates t ≤ 2^127 ∧ _ ∧ _ ∧ _) ∧ 9 ≤ t.c.fuel ∧ total t l g ≤ 2^47) ↔ _
  constructor
  · rintro ⟨⟨a,b,c,_,e,f,h,i⟩,d,k⟩
    exact ⟨a,b,c,d,e,f,h,i,k⟩
  · rintro ⟨a,b,c,d,e,f,h,i,k⟩
    exact ⟨⟨a,b,c,by omega,e,f,h,i⟩,d,k⟩

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)
    (fields : Roots → Fields t.c.index t.c.k) (v : ℕ → K)

def Reliable (s : Checked) (header : Roots → Fields s.design.c.index s.design.c.k) :=
  ∃ h : s.ready = true, law (failure (inputs s h) aux l header v) ≤ 1 / 2^128

theorem perDigest (pass : (dynamicTest t && test t l g) = true) :
    Reliable l aux v (dynamicWires t route wires) fields := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  have ok := (dynamicWires t route wires).valid room
  exact ⟨room,WhirHonestCompletionLimit.table aux l route t wires ok fields v
    ((exactTest t l route wires ok g).trans price)⟩

theorem perEntry (w : ι → Wiring t.c.m t.claim.n)
    (pass : (staticTest t w && test t l g) = true) :
    Reliable l aux v (fixedWires t route w) fields := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  have ok := (fixedWires t route w).valid room
  exact ⟨room,WhirHonestCompletionLimit.table aux l route t (w ∘ route) ok fields v
    ((exactTest t l route (w ∘ route) ok g).trans price)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletionTable
