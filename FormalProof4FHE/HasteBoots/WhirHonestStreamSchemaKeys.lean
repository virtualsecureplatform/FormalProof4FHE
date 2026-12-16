module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEntryWidth
import all FormalProof4FHE.HasteBoots.WhirHonestStreamKeys

@[expose] public section
/-! Normalize adaptive requests with the same schema and effective verifier settings. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSchemaKeys
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirHonestStreamAdvice (Advice)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
noncomputable section

open WhirHonestStreamEntries
open WhirHonestStreamEntryReplay (request)
open WhirHonestLayoutCodes (code Code shared)
open WhirHonestWideSelection (installed selector)
open WhirGoldFour (K)
open scoped Classical

abbrev Key := Schema × K × Code × Bool

def key (b : Request) : Key :=
  (schema b.table,b.advice.generator,code b.layout,b.install && shared (code b.layout))

theorem ready (b : Request) (w : World) (hit : value (audit b) w ≠ none) :
    b.table.ready = true := by
  by_contra no
  unfold audit installed selector WhirHonestGateVerifier.guard at hit
  simp only [dite_eq_right no,ite_self] at hit
  exact hit rfl

abbrev Payload (s : Schema) := (Digest → Entry s) × (Roots → Fields s.c.index s.c.k)

def dataOf (b : Request) (h : b.table.ready = true) : Payload (schema b.table) :=
  (entry b.table h,b.fields)

def assemble (s : Schema) (a : Advice) (l : Layout) (i : Bool) (v : Payload s) :=
  request s v.1 a l v.2 i

theorem recoverRequest (b : Request) (h : b.table.ready = true) :
    assemble (schema b.table) b.advice b.layout b.install (dataOf b h) = b := by
  rcases b with ⟨⟨d,r,ok⟩,a,l,f,i⟩
  dsimp only at h
  subst r
  rfl

structure Anchor where
  b : Request
  ok : b.table.ready = true

abbrev Anchor.s (c : Anchor) := schema c.b.table

def payload (c : Anchor) (b : Request) : Payload c.s :=
  if h : b.table.ready = true then
    if e : schema b.table = c.s then e ▸ dataOf b h else dataOf c.b c.ok
  else dataOf c.b c.ok

private theorem move (s t : Schema) (v : Payload s) (a : Advice) (l : Layout) (i : Bool)
    (c : Anchor) (h : s = t)
    (gen : a.generator = c.b.advice.generator) (layout : code l = code c.b.layout)
    (mode : (i && shared (code l)) = (c.b.install && shared (code c.b.layout))) (w : World) :
    value (audit (assemble s a l i v)) w =
      value (audit (assemble t c.b.advice c.b.layout c.b.install (h ▸ v))) w := by
  subst t
  exact WhirHonestStreamKeys.aligned (table s v.1) a c.b.advice l c.b.layout v.2
    i c.b.install gen layout mode w

theorem normalize (c : Anchor) (b : Request) (h : b.table.ready = true)
    (eq : key b = key c.b) (w : World) :
    value (audit b) w =
      value (audit (assemble c.s c.b.advice c.b.layout c.b.install (payload c b))) w := by
  simp only [key,Prod.mk.injEq] at eq
  obtain ⟨e,gen,layout,mode⟩ := eq
  have hs : schema b.table = c.s := e
  rw [payload,dite_eq_left h,dite_eq_left hs]
  exact (congrArg (fun z => value (audit z) w) (recoverRequest b h)).symm.trans
    (move _ _ (dataOf b h) b.advice b.layout b.install c hs gen layout mode w)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSchemaKeys
