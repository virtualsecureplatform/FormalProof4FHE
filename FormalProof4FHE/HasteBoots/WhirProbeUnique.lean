module
public import FormalProof4FHE.HasteBoots.WhirScalarRoots

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProbeUnique
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirMainInner (Readers schedule)
open WhirStageReader (Spec)
open WhirMultiProof (Cache extWord)
open WhirMerkleCache (cache)
open WhirSharedMachine (shared history)
open WhirOodBinding (Root pointTag select polynomial select_eq clash clash_count cap listed degree value_eq represents_poly)
open WhirGamma (completed)
open WhirCosetEvaluation (value)
open WhirRootReader (digest)
open WhirPriorScalars (View rate)
open WhirScalarRoots (price charge transform word)
open WhirMainProbe (cfg)
noncomputable section

variable {S R : Type} {q g p r b k d : ℕ} (step : S → OracleMachine.Command S R)
    (start : S) (ctx pr : Digest)

def Unique (q : ℕ) (u : World) (root : Input → Root d) :=
  ∀ pre post z, completed pr pointTag pre post z (shared u) (history step q start u).2 →
    ∀ a, (root pre).near a → ∀ y, value d a z = y →
      select d (root pre).book z y = polynomial d a

theorem protect (q round : ℕ) (src : (Fin (2^b) → WhirCosetFold.Block WhirGoldFour.K k) → Root d)
    (hb : b ≤ 15) (hk : k ≤ 4) :
    ∃ e : Set World, law e ≤ price q 1 + rate q (cap d) ∧
      ∀ u ∉ e, Unique step start pr q u (fun pre =>
        src (extWord ctx round (cache step start q u) (digest pre) b k)) := by
  let read := fun (c : Cache) (pre : Input) (_ : View 0) => src (extWord ctx round c (digest pre) b k)
  obtain ⟨e,sz,good⟩ := charge step start q pr pointTag (fun _ => 0) (fun _ => Fin.elim0)
    read (fun pre => transform (word ctx round (digest pre) hb hk) (fun x _ => src x))
    (fun _ x => clash d x.book) (cap d) (fun _ _ => clash_count _ _)
  refine ⟨e,sz,?_⟩
  intro u out pre post z done a near y eq
  exact select_eq (good u out pre post z done (fun _ => 0) (fun i => Fin.elim0 i))
    ⟨listed _ _ near,degree _ _,(value_eq (degree d a) (represents_poly d a) z).symm.trans eq⟩

variable (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r)

def Checks (u : World) :=
  let a := cfg step ctx pr grind base spec (cache step start q u)
  Unique step start pr q u (fun pre => a.first.dst pre 0) ∧
  Unique step start pr q u (fun pre => a.second.dst pre 0) ∧
  Unique step start pr q u (fun pre => a.third.dst pre 0)

def cost (q : ℕ) := (price q 1 + rate q (cap 17)) + ((price q 1 + rate q (cap 13)) +
  (price q 1 + rate q (cap 9)))

theorem all :
    ∃ exc : Set World, law exc ≤ cost q ∧
      ∀ u ∉ exc, Checks step start ctx pr grind base spec u := by
  obtain ⟨e,se,he⟩ := protect step start ctx pr q 1 (schedule pr grind base).second.src
    (by decide) (by decide)
  obtain ⟨f,sf,hf⟩ := protect step start ctx pr q 2 (WhirMainChecks.third pr grind base).src
    (by decide) (by decide)
  obtain ⟨a,sa,ha⟩ := protect step start ctx pr q 3 (schedule pr grind base).last.src
    (by decide) (by decide)
  refine ⟨e ∪ (f ∪ a),(measure_union_le _ _).trans
    (add_le_add se ((measure_union_le _ _).trans (add_le_add sf sa))),?_⟩
  intro u out
  simp only [Set.mem_union,not_or] at out
  exact ⟨he u out.1,hf u out.2.1,ha u out.2.2⟩

end
end FormalProof4FHE.HasteBoots.WhirProbeUnique
