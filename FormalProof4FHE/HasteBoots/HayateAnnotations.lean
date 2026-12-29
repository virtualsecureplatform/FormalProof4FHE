module
public import FormalProof4FHE.HasteBoots.HayateTyped

@[expose] public section
/-!
# A verifier which reads phase data directly from prover messages

The prover sends the typed data with its message before receiving
each challenge. Erasing these data gives the original conversation.
An accepted conversation admits an accepted annotation exactly when
each visited phase has a representation. This last equivalence is
pointwise. Generating the messages online requires these data to be
available at the corresponding prover turns.
-/
namespace FormalProof4FHE.HasteBoots.HayateAnnotations

open HayateKnowledge (History)
open HayateProfiles (Tape)
open HayateInteraction (Game)
open HayateCircuit (Claim)
open HayateCompiler (Estimate)
open HayateAnnounce (Schema registered displayed)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

variable {M A : Type} {k : ℕ} {bs : List Bool} (v : Game M A k bs) (s : Schema v)

abbrev Message := M × s.Data

def erase (h : History (Message v s)) : History M :=
  h.map fun z => (z.1.1,z.2)

def plain : Game (Message v s) A k bs where
  positive := v.positive
  program c h := v.program c (erase v s h)
  check c h := v.check c (erase v s h)

def schema : Schema (plain v s) :=
  s.pull fun z : Claim k × History (Message v s) => (z.1,erase v s z.2)

def label : HayateAnnounce.Parser (schema v s) := fun _ _ m => some m.2

def verifier := registered (plain v s) (schema v s) (label v s)

theorem estimate (ok : v.recovers) (limit : v.verifier.rounds ≤ 2^19) :
    Estimate (verifier v s) := by
  refine HayateAnnounce.pq128 (schema v s) (label v s) ?_ limit
  exact fun c t z log safe run pass => ok c (erase v s t) z log safe run pass

variable (c : Claim k) (h : History M)

def representable := ∀ i : Fin h.length, ∃ l,
  s.shows (c,h) (Game.answers (h.take i.val)) l

def write (d : Fin h.length → s.Data) : History (Message v s) :=
  List.ofFn fun i => ((h[i.val].1,d i),h[i.val].2)

theorem erase_write (d : Fin h.length → s.Data) :
    erase v s (write v s h d) = h := by
  apply List.ext_getElem
  · simp [erase,write]
  intro i hi he
  simp [erase,write]

theorem answers (a : History (Message v s)) (i : ℕ) :
    Game.answers (a.take i) = Game.answers ((erase v s a).take i) := by
  simp only [erase,Game.answers,List.map_take,List.map_map]
  rfl

theorem complete (a : History (Message v s)) :
    (verifier v s).complete c a ↔ v.complete c (erase v s a) ∧
      displayed (schema v s) (label v s) c a := by
  have eq : Game.answers a = Game.answers (erase v s a) := by
    simp only [Game.answers,erase,List.map_map]
    rfl
  simp only [verifier,Game.complete,registered,plain,eq]

theorem annotates (d : Fin h.length → s.Data)
    (hd : ∀ i, s.shows (c,h) (Game.answers (h.take i.val)) (d i)) :
    displayed (schema v s) (label v s) c (write v s h d) := by
  intro j
  let i : Fin h.length := ⟨j.val,by simpa only [write,List.length_ofFn] using j.isLt⟩
  refine ⟨d i,?_,?_⟩
  · change some (((write v s h d)[j.val]).1.2) = some (d i)
    simp only [write,List.getElem_ofFn]
    rfl
  rw [answers]
  change s.shows (c,erase v s (write v s h d)) _ (d i)
  rw [erase_write]
  exact hd i

theorem iff_erase : (∃ a, erase v s a = h ∧ (verifier v s).complete c a) ↔
    v.complete c h ∧ representable v s c h := by
  constructor
  · rintro ⟨a,rfl,pass⟩
    obtain ⟨ok,showing⟩ := (complete v s c a).mp pass
    refine ⟨ok,?_⟩
    intro i
    let j : Fin a.length := ⟨i.val,by simpa only [erase,List.length_map] using i.isLt⟩
    obtain ⟨l,_,hl⟩ := showing j
    rw [answers] at hl
    exact ⟨l,hl⟩
  rintro ⟨ok,showing⟩
  choose d hd using showing
  refine ⟨write v s h d,erase_write v s h d,(complete v s c _).mpr ⟨?_,annotates v s c h d hd⟩⟩
  rwa [erase_write]

end
end FormalProof4FHE.HasteBoots.HayateAnnotations
