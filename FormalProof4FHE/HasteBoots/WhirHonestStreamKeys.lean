module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamHeaders

@[expose] public section
/-! Normalize the layout, generator and collector path before comparing realized headers. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamKeys
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestFourRoots (Roots)
open WhirHonestStreamHeaders (Header roots replace)
open WhirHonestGateTable (Checked inputs)
open WhirHonestLayoutCodes (code Code shared)
open WhirHonestStreamAdvice (Advice)
open WhirHonestLayout (Layout)
open WhirGoldFour (K)
open scoped Classical
noncomputable section
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestWideSelection (installed selector)
open WhirHonestSelectedVerifier (check)

abbrev Key := Checked × K × Code × Bool

def key (r : Request) : Key :=
  (r.table,r.advice.generator,code r.layout,r.install && shared (code r.layout))

def fields (r b : Request) : Roots → Header r.table :=
  if h : b.table = r.table then h ▸ b.fields else r.fields

private theorem aligned (s : Checked) (a b : Advice) (l m : Layout)
    (f : Roots → Header s) (i j : Bool)
    (gen : a.generator = b.generator) (layout : code l = code m)
    (mode : (i && shared (code l)) = (j && shared (code m))) (w : World) :
    value (audit ⟨s,a,l,f,i⟩) w = value (audit ⟨s,b,m,f,j⟩) w := by
  unfold audit installed selector WhirHonestGateVerifier.guard
  dsimp only
  by_cases h : s.ready = true
  · let u := inputs s h
    obtain ⟨pa,qa⟩ := WhirHonestStreamAdvice.programs (fixed u) (plans u) (space u) l f a b gen
    have pb := WhirHonestLayoutPrograms.installed layout (fixed u) (plans u) (space u) b.aux f
    have qb := WhirHonestLayoutPrograms.transcript layout (fixed u) (plans u) (space u) b.aux f
    simp only [u] at pa qa pb qb
    simp only [dite_eq_left h,pa,qa,pb,qb]
    rw [layout] at mode
    by_cases together : shared (code m) = true
    · simp only [together,Bool.and_true] at mode
      rw [mode]
    · have early : WhirHonestParent.Early m := Classical.byContradiction fun no =>
        together (WhirHonestLayoutCodes.together m no)
      have eq := WhirHonestStreamEarly.agreement (fixed u) (plans u) (space u) b.aux m f early w
      simp only [u] at eq
      split <;> split <;> simp only [WhirHonestSelectedVerifier.audit,result,eq]
  · simp only [dite_eq_right h,ite_self]

theorem normalize (r b : Request) (h : key b = key r) (w : World) :
    value (audit b) w = value (audit (replace r (fields r b))) w := by
  obtain ⟨s,a,l,f,i⟩ := b
  obtain ⟨t,d,m,g,j⟩ := r
  simp only [key,Prod.mk.injEq] at h
  obtain ⟨rfl,gen,layout,mode⟩ := h
  simp only [replace,fields]
  exact aligned s a d l m f i j gen layout mode w

theorem representative (r b : Request) (h : key b = key r) (w : World)
    (f : Roots → Header r.table) (agree : fields r b (roots r w) = f (roots r w)) :
    value (audit b) w = value (audit (replace r f)) w := by
  rw [normalize r b h w]
  exact WhirHonestStreamHeaders.localize (replace r (fields r b)) f w agree

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamKeys
