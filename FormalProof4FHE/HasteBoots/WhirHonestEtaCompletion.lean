module
public import FormalProof4FHE.HasteBoots.WhirHonestEtaSelector

@[expose] public section
/-! Combine the two exceptional sets on the same shared oracle.
The fixed case no longer needs a successful draw or nonce premise. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEtaCompletion
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirGoldFour (K)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Early Clean seed)
open WhirHonestHeader (Header finish complete)
open WhirHonestProver (throughEta start)
open WhirHonestEtaSelector (program limit budget hit)
open WhirHonestDrawHeader (Remaining)
open WhirHonestPostReplay (Small)
open WhirHonestPostRisk (commands)
open WhirHonestStatement (Lookups)
open WhirPbsRelation (circuit)
open WhirGroundQueries (answer)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (c : Case) (h : Header) (a b d : Memory) (v : ℕ → K)

def tailRisk := WhirHonestPostRisk.risk aux c.fuel (commands c.fuel (limit l c) g)

def risk :=
  WhirHonestDrawSearch.risk c.fuel
    (WhirHonestDrawRisk.limit c.fuel (WhirHonestFourRoots.budget l) c.k) + tailRisk aux l c

theorem remaining (early : Early l) (grind : g = 17 ∨ g = 18) (pos : 0 < c.fuel) :
    law {w | ¬ ∃ ns, Small g 267 ns ∧ Remaining aux l c h a b d v w ns} ≤
      tailRisk aux l c := by
  refine (measure_mono ?_).trans (WhirHonestPostRisk.bound aux c.fuel
    (program aux l c h a b d v) (limit l c) grind pos)
  intro w bad
  refine ⟨budget aux l c h a b d v w early,?_⟩
  let p := finish aux l w c h a b d
  let s := seed aux l w c a b d
  cases eq : answer (throughEta aux w c p a b d s v) w with
  | none =>
    exfalso
    have lt : (0 : ℕ) < WhirHonestMining.cap g 267 := by
      unfold WhirHonestMining.cap
      positivity
    refine bad ⟨⟨0,0,0,0⟩,⟨lt,lt,lt,lt⟩,?_⟩
    intro fo found
    cases eq.symm.trans found
  | some fo =>
    refine ⟨start c p a b d v fo.1 fo.2,hit aux l c h a b d v w early fo eq,rfl,?_⟩
    rintro ⟨ns,small,good⟩
    refine bad ⟨ns,small,?_⟩
    intro other found
    have same := Option.some.inj (eq.symm.trans found)
    subst other
    exact good

def Failed (w : World) :=
  let p := finish aux l w c h a b d
  WhirRadixRows.Valid (circuit c p) a (WhirPbsWord.memory (circuit c p) a) ∧
  Lookups c p a b d ∧ ¬ ∃ ns, Small g 267 ns ∧ complete aux l w c h a b d v ns

theorem grouped (early : Early l) (grind : g = 17 ∨ g = 18) (pos : 0 < c.fuel) :
    law {w | Clean aux l w c a b d ∧ Failed aux l c h a b d v w} ≤ risk aux l c := by
  have left := WhirHonestDrawHeader.completion aux l c h a b d v early pos
  have right := remaining aux l c h a b d v early grind pos
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add left right))
  rintro w ⟨clean,valid,lookup,bad⟩
  by_cases yes : ∃ ns, Small g 267 ns ∧ Remaining aux l c h a b d v w ns
  · obtain ⟨ns,small,rest⟩ := yes
    exact .inl ⟨valid,lookup,clean,ns,rest,fun ok => bad ⟨ns,small,ok⟩⟩
  · exact .inr yes

theorem single (grind : g = 17 ∨ g = 18) (pos : 0 < c.fuel) :
    law {w | Failed aux standalone c h a b d v w} ≤ risk aux standalone c := by
  refine (measure_mono ?_).trans (grouped aux standalone c h a b d v WhirHonestParent.early grind pos)
  intro w bad
  exact ⟨WhirHonestParent.separate aux w c a b d,bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestEtaCompletion
