module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamProfile
import all FormalProof4FHE.HasteBoots.WhirHonestStreamCache

@[expose] public section
/-! Charge only streams read on the observed path to the adaptively selected case. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamCases
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirLogSelection (Case)
open WhirPbsRelation (inconsistent)
open WhirHonestStreamProfile
open WhirHonestStreamPrice (cap)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestStreamCache (keys packed span valid extent current)
open WhirHonestLocalScope (clean)
open WhirLifetimeSearch (path member)
open WhirSharedMachine (shared)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X)

theorem localReplay (w : World) (h : clean p w) :
    value (packed p) w = value p w ∧ cost (packed p) w ≤ (keys (path p w)).card := by
  have hv : valid (span p) (path p w) := by
    intro o ho
    exact ⟨h o ho,(Finset.le_sup (f := extent) (List.mem_toFinset.mpr ho)).trans
      (Finset.le_sup (f := fun l => l.toFinset.sup extent) (member p w))⟩
  obtain ⟨eq,le⟩ := WhirHonestStreamCache.step (span p) ∅ (fun _ => []) p w
    (by simp [current]) hv
  rw [Finset.sdiff_empty] at le
  exact ⟨eq,le⟩

variable (read : X → Option Case) (r : Profile)

def within (q : ℕ) : Set World := {w | clean p w ∧ ∃ c, read (value p w) = some c ∧ profile c = r ∧
  (keys (path p w)).card + c.budget ≤ q ∧ w ∈ inconsistent c}

def bad := within p read r cap

private def select (fallback : Choice r) (x : X) : Choice r :=
  if h : ∃ s : Choice r, ∀ c, read x = some c → Covers r c s then h.choose else fallback

private theorem covers (fallback : Choice r) (x : X) (c : Case) (hc : read x = some c)
    (eq : profile c = r) (w : World) (wrong : w ∈ inconsistent c) :
    Covers r c (select read r fallback x) := by
  obtain ⟨s,hs⟩ := existsChoice r c eq w wrong
  unfold select
  split
  · rename_i h
    exact h.choose_spec c hc
  · rename_i h
    refine False.elim (h ⟨s,?_⟩)
    intro d hd
    cases Option.some.inj (hc.symm.trans hd)
    exact hs

theorem priced (q : ℕ) (hq : q ≤ 2^128) : law (within p read r q) ≤
    WhirHonestWideOpening.price r.pow18 q (window r.n) r.n := by
  let _ := r.nz
  rcases Set.eq_empty_or_nonempty (within p read r q) with empty|⟨v,_,c,_,eq,_,h⟩
  · rw [empty,measure_empty]
    exact zero_le
  obtain ⟨s,_⟩ := existsChoice r c eq v h
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveClaims.simultaneous r.pow18 r.d r.ctx q (window r.n)
    (packed p) (select read r s) (WhirHonestStreamCache.guarded p) hq
  refine (measure_mono ?_).trans se
  rintro w ⟨ok,d,hd,eqd,room,wrong⟩
  by_contra out
  obtain ⟨same,le⟩ := localReplay p w ok
  obtain ⟨short,a,hit,no⟩ := covers read r s _ d hd eqd w wrong w wrong
  have good := he w out
  dsimp only at good
  change WhirGroundQueries.answer (packed p) w = value p w at same
  rw [same] at good
  exact no (good ((Nat.add_le_add le short).trans room) a hit)

theorem registered : law (bad p read r) ≤ 1 / 2^81 :=
  (priced p read r cap WhirHonestStreamPrice.range).trans
    (WhirHonestStreamPrice.full _ _ _ (size r.n))

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamCases
