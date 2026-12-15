module
public import FormalProof4FHE.HasteBoots.WhirHonestRegistryComplete

@[expose] public section
/-! Check auxiliary-only template equations on the seed before sampling.
The test remains exact for these equations after registry installation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSeedRows
open InputIndexedOracle
open WhirFixedAssignment (Fixed assignment)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestRegistryPlacement (Within selected)
open WhirHonestRegistryReplay (key updated)
open WhirHonestCompiledPackage (parent)
open WhirHonestCommitPlan (Fields)
open WhirHonestFourRoots (Roots)
open WhirHonestStageRegistry (entry)
open WhirHonestMatchedSampling (Matched)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestBaseCircuit (Template linear)
open WhirHonestSeparation (template)
open WhirHonestHeader (Header)
open WhirRootRegistration (packets)
noncomputable section

variable (u : Fixed) (x : InputPlan u)

def row := x.base.job.layout.plan.template.equations

def test : Bool :=
  decide (∀ i, (row u x i).gate = [] ∧
    (row u x i).constant = -WhirOtp.eval u.aux (row u x i).aux)

theorem blank (empty : ∀ i, row u x i =
    (WhirAuxBuilder.constant (m := u.base.m) 0).row) : test u x = true := by
  apply decide_eq_true
  intro i
  rw [empty]
  exact ⟨rfl,neg_zero.symm⟩

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (w : World) (fields : Roots → Fields u.base.index u.base.k) (y : InputPlan u)

theorem preserved (first : FirstOnly l) (ok : Matched aux l u x fields w y)
    (room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w y)) (h : Header) :
    let pkg := entry u.base.d u.base.fuel u.aux w y
    let f := updated aux l u w pkg room
    let p := parent f y w aux l h
    (template (assignment f) p).equations = row u x := by
  intro pkg f p
  have eq := selected u _ pkg room p
    (WhirHonestRegistryReplay.selected aux l u w pkg room y first h)
  change (packets f.base.reg p).job.layout.plan.template.equations = _
  rw [eq]
  obtain ⟨_,_,_,rfl⟩ := ok.refreshed
  rfl

theorem exact_test (first : FirstOnly l) (ok : Matched aux l u x fields w y)
    (room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w y)) (h : Header) :
    let pkg := entry u.base.d u.base.fuel u.aux w y
    let f := updated aux l u w pkg room
    let p := parent f y w aux l h
    test u x = true ↔ (∀ i, (row u x i).gate = []) ∧ Template (assignment f) p := by
  intro pkg f p
  have eq := preserved u x aux l w fields y first ok room h
  rw [test,decide_eq_true_eq]
  constructor
  · intro pass
    refine ⟨fun i => (pass i).1,linear _ _ ?_ ?_⟩
    · intro i
      rw [eq]
      exact (pass i).1
    · intro i
      rw [eq]
      exact (pass i).2
  · rintro ⟨empty,valid⟩ i
    have zero := valid.rows i
    rw [eq,WhirAuxLinear.Equation.value,empty] at zero
    have nil : ∀ m, WhirOtp.eval m [] = 0 := fun _ => rfl
    rw [nil,add_zero] at zero
    exact ⟨empty i,eq_neg_of_add_eq_zero_left zero⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestSeedRows
