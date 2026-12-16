module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEntryReplay

@[expose] public section
/-! Charge only the entry index at row zero and the header index at the realized roots. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEntryMenu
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

open MeasureTheory
open WhirHonestStreamEntries
open WhirHonestLayoutCodes (code Code shared)
open WhirHonestStreamRouting (program)
open WhirHonestStreamVerdict (loss)
open WhirHonestStreamHeaderMenu (select)
open WhirGoldFour (K)

variable {X I J : Type} (p : Program X) (s : Schema)
    (entries : Digest → I → Entry s) (choose : X → Digest → I)
    (a : X → Advice) (l : X → Layout) (install : X → Bool)
    (menu : I → K → Code → Bool → Roots → J → Fields s.c.index s.c.k)
    (pick : X → Roots → J)

def route (x : X) : Request :=
  let c := code (l x)
  WhirHonestStreamEntryReplay.request s (fun d => entries d (choose x d)) (a x) (l x)
    (fun rs => menu (choose x (rs 0)) (a x).generator c (install x && shared c) rs (pick x rs))
    (install x)

def column (i : I) := select (table s (fun d => entries d i)) a l install (menu i) pick

private theorem rowZero (r : Digest → Entry s) (b : Advice) (m : Layout)
    (f : Roots → Fields s.c.index s.c.k) (i : Bool) (w : World) :
    WhirHonestStreamHeaders.roots (WhirHonestStreamEntryReplay.request s r b m f i) w 0 =
      value (first s b m) w := by
  have init : WhirHonestQueryPhases.initial (base s r) (plan s r) b.aux m = initial s r b m := rfl
  unfold WhirHonestStreamHeaders.roots WhirHonestStreamEntryReplay.request
  dsimp only
  rw [dite_eq_left (show (table s r).ready = true from rfl)]
  exact (congrArg (fun q : Program Roots => value q w 0) init).trans (digest s r b m w)

open WhirHonestStreamEntryReplay (request)

private theorem both (r t : Digest → Entry s) (b : Advice) (m : Layout)
    (f g : Roots → Fields s.c.index s.c.k) (i : Bool) (w : World)
    (h : r (value (first s b m) w) = t (value (first s b m) w))
    (e : ∀ rs : Roots, rs 0 = value (first s b m) w → f rs = g rs) :
    value (audit (request s r b m f i)) w = value (audit (request s t b m g i)) w :=
  (WhirHonestStreamHeaders.localize (request s r b m f i) g w
    (e _ (rowZero s r b m f i w))).trans
    (WhirHonestStreamEntryReplay.localize b m w s r t g i h)

theorem replay (w : World) :
    ∃ i, value (program p (route s entries choose a l install menu pick)) w =
      value (program p (column s entries a l install menu pick i)) w := by
  let x := value p w
  let d := value (first s (a x) (l x)) w
  let i := choose x d
  let r := fun z => entries z (choose x z)
  let b := route s entries choose a l install menu pick x
  let g := (column s entries a l install menu pick i x).fields
  refine ⟨i,?_⟩
  rw [program,result,program,result]
  refine both s r (fun z => entries z i) (a x) (l x) b.fields g (install x) w rfl ?_
  intro rs e
  let c := code (l x)
  let response := fun j => menu j (a x).generator c (install x && shared c) rs (pick x rs)
  exact congrArg (fun z => response (choose x z)) e

variable [Fintype I] [Fintype J]

omit [Fintype J] in
theorem transfer (ε : ENNReal)
    (bound : ∀ i, law (loss (program p (column s entries a l install menu pick i))) ≤ ε) :
    law (loss (program p (route s entries choose a l install menu pick))) ≤
      Fintype.card I * ε := by
  let e := fun i => loss (program p (column s entries a l install menu pick i))
  refine (measure_mono ?_).trans ((measure_iUnion_le e).trans ?_)
  · rintro w ⟨u,h,bad⟩
    obtain ⟨i,eq⟩ := replay p s entries choose a l install menu pick w
    exact Set.mem_iUnion.mpr ⟨i,u,eq.symm.trans h,bad⟩
  rw [tsum_fintype]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i => fun _ => bound i)

theorem fixedGenerator (g : K) (eq : ∀ x, (a x).generator = g) :
    law (loss (program p (route s entries choose a l install menu pick))) ≤
      Fintype.card I * ((115 * Fintype.card J : ℕ) * (1 / 2^78)) :=
  transfer p s entries choose a l install menu pick _ fun i =>
    WhirHonestStreamHeaderMenu.fixedGenerator p (table s (fun d => entries d i)) a l install (menu i) pick g eq

theorem adaptive :
    law (loss (program p (route s entries choose a l install menu pick))) ≤
      Fintype.card I * ((115 * Fintype.card J : ℕ) * (1 / 2^62)) :=
  transfer p s entries choose a l install menu pick _ fun i =>
    WhirHonestStreamHeaderMenu.adaptive p (table s (fun d => entries d i)) a l install (menu i) pick

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEntryMenu
