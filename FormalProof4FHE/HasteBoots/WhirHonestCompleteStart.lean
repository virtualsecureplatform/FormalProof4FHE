module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePrelude
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteCollect
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteBoot

@[expose] public section
/-! Transfer the collected case to the fixed public profile, accounting for all verifier phases. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteStart
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirHonestStreamProfile (Profile profile)
open WhirHonestAdaptivePlan (cost value)
open WhirHonestParentChecked (initial staged)
open WhirHonestStreamDesign (Request prepare)
open WhirHonestStreamEightyGame (rows)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestCompleteCollect (sampled picked price collector)
open WhirHonestCompleteBody (body)
open WhirHonestCompletePrelude (Branches execute)
open WhirHonestCompleteLogs (Pair)
open WhirHonestAdaptiveReceipts (checks)
open WhirHonestCompiled (spec)
open WhirHonestLoop (Run)
open WhirFixedAssignment (compiled)
open WhirForkVerifier (Wire)
open WhirAuxFork (Parent)
open WhirHonestCompleteResponse (budget)
open WhirHonestStreamPrice (cap)
noncomputable section

variable (r : Request) (w : World) (a : Parent)

private theorem transfer (p q : Profile) (k : ℕ) (f : Wire p.k) (g : Wire q.k)
    (eq : p = q) (same : HEq f g)
    (ok : value (initial p k r) w = some (a,f)) (le : cost (initial p k r) w + budget k p.k ≤ cap) :
    value (initial q k r) w = some (a,g) ∧ cost (initial q k r) w + budget k q.k ≤ cap := by
  subst q
  cases eq_of_heq same
  exact ⟨ok,le⟩

def Receipts (c : Case) (f : Wire c.k) (extra : ℕ) :=
  ∃ (hl : 0 < c.gl) (hr : 0 < c.gr) (xs x y ys : List Observation),
    Branches c hl hr w a (body f) xs ∧ Pair w c a x y ∧ Run w (checks c hl hr a) () ys ∧
    extra + (xs.length + (c.rl+c.rr+8)*(c.fuel+3) + ys.length) + budget c.fuel c.k ≤ cap

theorem start (p : Profile) (k : ℕ) (f : Wire p.k) (h : r.table.ready = true)
    (first : FirstOnly r.layout) (mode : r.install = false) (small : rows r.table)
    (hit : sampled r h w) (c : Case) (eq : compiled (picked r h w) = c)
    (same : profile c = p) (fuel : c.fuel = k)
    (g : Wire c.k) (castWire : HEq g f) (mult : g.mult = (spec c a).claims)
    (ok : Receipts w a c g (price r h)) :
    value (initial p k r) w = some (a,f) ∧ cost (initial p k r) w + budget k p.k ≤ cap := by
  subst k
  obtain ⟨found,le⟩ := collector r h w first mode hit
  obtain ⟨hl,hr,xs,x,y,ys,branches,stages,main,room⟩ := ok
  obtain ⟨yes,bound⟩ := execute c hl hr w a (body g) branches stages main
  obtain ⟨run,calls⟩ := WhirHonestCompleteBoot.initialRun (staged c) hl hr r w _ small found
    (congrArg staged eq) a g mult yes
  apply transfer r w a (profile c) p c.fuel g f same castWire run
  rw [show cost (initial (profile c) c.fuel r) w = _ from calls]
  exact (Nat.add_le_add (Nat.add_le_add le bound) le_rfl).trans room

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteStart
