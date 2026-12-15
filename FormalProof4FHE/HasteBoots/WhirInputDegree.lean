module
public import FormalProof4FHE.HasteBoots.WhirSwitchWork

@[expose] public section
/-! The selector-independent input degree is controlled by conflicting
accepting logs. All cases are compared to a single background tape. -/
namespace FormalProof4FHE.HasteBoots.WhirInputDegree
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Trace Case seen record)
open WhirSwitchWork (extra fee)
open WhirInputSwitch (key)
open WhirCompactSelection (charge)
open WhirPreludeCases (logs tape)
open WhirLifetimeSearch (prefixAt)
open WhirMerkleCache (keys)
open OracleMachine (Command)
open scoped Classical
noncomputable section

def conflict (x : Input) (v : World) (c : Case) :=
  ∃ r ∈ logs (c.withMode true).verifier, ∃ j : ℕ,
    .inl (x,j) ∈ seen r ∧ v (.inl (x,j)) ≠ tape r (.inl (x,j))

theorem stream {r : Trace} {i : Coordinate} (m : i ∈ seen r) :
    ∃ j : ℕ, i = .inl (key i,j) := by
  cases i with
  | inl p => exact ⟨p.2,rfl⟩
  | inr p =>
    obtain ⟨o,ho,h⟩ := Finset.mem_biUnion.mp m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
    cases a <;> simp [WhirSharedMachine.view,ObservationReplay.coordinates] at h

variable {S : Type} (step : S → Command S Case) (start : S)

def within (domain : Set Case) :=
  ∀ q c, c ∈ WhirReplayPool.options step start q → c ∈ domain

theorem necessary {q : ℕ} {l : Trace} {x : Input} {c : Case}
    (m : c ∈ extra step start q l x) : conflict x (tape l) c := by
  obtain ⟨_,_,_,_,r,hr,i,hi,k,ne⟩ :=
    WhirInputSwitch.changed step start q (Finset.mem_sdiff.mp m).1
  have hit := (Finset.mem_inter.mp hi).2
  obtain ⟨j,h⟩ := stream hit
  rw [k] at h
  exact ⟨r,hr,j,h ▸ hit,h ▸ ne⟩

theorem inside {domain : Set Case} (ok : within step start domain) (q : ℕ) (l : Trace) (x : Input) :
    (extra step start q l x : Set Case) ⊆ domain :=
  fun c m => ok q c (Finset.mem_filter.mp (Finset.mem_sdiff.mp m).1).1

/-- A uniform limit over finite subsets also covers infinite domains. -/
def limit (domain : Set Case) (d : ℕ) :=
  ∀ (s : Finset Case), ↑s ⊆ domain → ∀ x v, (∀ c ∈ s, conflict x v c) → s.card ≤ d

theorem degree {domain : Set Case} {d : ℕ} (ok : within step start domain)
    (h : limit domain d) (q : ℕ) (l : Trace) (x : Input) :
    (extra step start q l x).card ≤ d :=
  h _ (inside step start ok q l x) x (tape l) fun _ m => necessary step start m

theorem compact {domain : Set Case} {d : ℕ} (ok : within step start domain)
    (h : limit domain d) (pow18 : Bool)
    (size : ∀ c ∈ domain, WhirCompactSelection.small c ∧ c.pow18 = pow18)
    (budget : (∫⁻ w, WhirSwitchWork.reads step start w ∂law) * d ≤ if pow18 then 17 else 10) :
    law (WhirForcedLifetime.uncertified step start) ≤ 1 / 2^80 :=
  WhirSwitchWork.compact step start pow18 d (fun n c m => size c (ok n c m))
    (fun q l _ x _ => degree step start ok h q l x) budget

/-- For a finite domain, only coordinates appearing in accepting logs
are needed to evaluate the maximum. -/
def coords (s : Finset Case) :=
  s.biUnion fun c => (logs (c.withMode true).verifier).biUnion seen

abbrev Values (s : Finset Case) := ↥(coords s) → Byte

def extend (s : Finset Case) (a : Values s) : World := fun i =>
  if h : i ∈ coords s then a ⟨i,h⟩ else 0

def affected (s : Finset Case) (x : Input) (v : World) := s.filter (conflict x v)

def maximum (s : Finset Case) :=
  ((coords s).image key).sup fun x =>
    Finset.univ.sup fun a : Values s => (affected s x (extend s a)).card

theorem computed (s : Finset Case) (d : ℕ) : limit ↑s d ↔ maximum s ≤ d := by
  constructor
  · intro h
    apply Finset.sup_le
    intro x _
    apply Finset.sup_le
    intro a _
    exact h _ (Finset.filter_subset _ _) x (extend s a) fun _ m => (Finset.mem_filter.mp m).2
  · intro h t ht x v all
    by_cases ne : t.Nonempty
    · let a : Values s := fun i => v i.val
      have coord (c : Case) (m : c ∈ t) (r : Trace) (hr : r ∈ logs (c.withMode true).verifier)
          (j : ℕ) (hit : .inl (x,j) ∈ seen r) : Sum.inl (x,j) ∈ coords s :=
        Finset.mem_biUnion.mpr ⟨c,ht m,Finset.mem_biUnion.mpr ⟨r,hr,hit⟩⟩
      have k : x ∈ (coords s).image key := by
        obtain ⟨c,m⟩ := ne
        obtain ⟨r,hr,j,hit,_⟩ := all c m
        exact Finset.mem_image.mpr ⟨_,coord c m r hr j hit,rfl⟩
      have sub : t ⊆ affected s x (extend s a) := by
        intro c m
        obtain ⟨r,hr,j,hit,diff⟩ := all c m
        exact Finset.mem_filter.mpr ⟨ht m,r,hr,j,hit,by
          simpa only [extend,dite_eq_left (coord c m r hr j hit),a] using diff⟩
      unfold maximum at h
      simp only [Finset.sup_le_iff] at h
      exact (Finset.card_le_card sub).trans (h x k a (Finset.mem_univ _))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]
      exact Nat.zero_le _

end
end FormalProof4FHE.HasteBoots.WhirInputDegree
