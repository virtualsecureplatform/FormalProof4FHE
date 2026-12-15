module
public import FormalProof4FHE.HasteBoots.WhirHonestDenseStage

@[expose] public section
/-! Check the two original layouts once, before selecting a world,
resizing the specifications or choosing a source recipe. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes
open InputIndexedOracle
open WhirStageReader (Spec resize)
open WhirStageWire (Shape Book)
open WhirLogSelection (Case)
open WhirHonestDestinations (check checked compatible)
open WhirHonestDenseStage (Layout spec)
open WhirHonestReaderSetup (Instance Plan)
open WhirHonestPackageFields (Routes)
open WhirHonestPackageSampler (Recipe)

def pair {p q r s : ℕ} (l : Spec p r) (z : Spec q s) := check l.book && check z.book

def test (c : Case) := pair c.l c.z

noncomputable section

variable {p q r s : ℕ}

theorem dense {sh zh : Shape} {t v : ℕ} (b : Book sh p r t) (d : Book zh q s v)
    (l : Layout b) (z : Layout d) : pair (spec b l) (spec d z) = true := by
  simp only [pair,WhirHonestDenseStage.checked,Bool.and_self]

theorem resized (l : Spec p r) (h : p = q) : check (resize l h).book = check l.book := by
  subst q
  rfl

theorem routes {l : Spec p r} {z : Spec q s} {br ks : WhirLookupRegistration.Setup}
    {n m k : ℕ} (x : Recipe l z br ks n m k) (ok : pair l z = true) : Routes x := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨compatible _ ((checked _).mp ((resized l x.base.leftWidth).trans a)) x.br.src,
    compatible _ ((checked _).mp ((resized z x.base.rightWidth).trans b)) x.ks.src⟩

theorem automatic {w : World} (i : Instance w) (ok : test i.c = true) (x : Plan i.c w) :
    Routes x := routes x ok

end
end FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes
