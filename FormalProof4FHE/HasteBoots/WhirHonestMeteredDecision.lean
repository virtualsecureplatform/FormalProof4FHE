module
public import FormalProof4FHE.HasteBoots.WhirHonestReachedTable

@[expose] public section
/-! Allow either nonce budget at each digest. A maximal candidate set fixes one budget for the entire proof. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMeteredDecision
open NativeRootMessage (Digest)
open WhirHonestReachable (Keys capacity checked rows wires image)
open WhirHonestReachableScore (count maximum least)
open WhirHonestReachedTable (ready short total)
open WhirHonestGateTable (Table design)
open WhirHonestGateInputs (Design build check)
open WhirHonestQueryInputs (fixed plans)
open WhirPbsHonest (Wiring)
open WhirHonestWireShape (Data)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
noncomputable section

variable (g : ℕ) (l : Layout)

def shortScore {ι : Type} (t : Table ι) (e : ℕ) :=
  WhirHonestMeteredScore.fits t.c.fuel (WhirHonestCompletionTable.initial t l) e
    (WhirHonestCompletionTradeoff.preCost t l) (total t g l)

def score {ι : Type} (t : Table ι) (e : ℕ) :=
  shortScore g l t e || WhirHonestProfileTable.score t g l e

theorem smaller {ι : Type} (t : Table ι) {e b : ℕ} (le : e ≤ b)
    (pass : score g l t b = true) : score g l t e = true := by
  rw [score,Bool.or_eq_true_iff] at pass ⊢
  rcases pass with h|h
  · left
    unfold shortScore WhirHonestMeteredScore.fits at h ⊢
    apply decide_eq_true
    refine le_trans ?_ (of_decide_eq_true h)
    unfold WhirHonestCompletionScore.score
    gcongr
  · exact .inr (WhirHonestProfileTable.smaller t g l le h)

def criterion (i : Design) :=
  ∃ ok : ∀ r, check i r = true,
    0 < i.c.attempts ∧ WhirHonestCheckedRoutes.test i.c = true ∧
    (∀ r, WhirHonestStableRows.test (fixed (build i ok)) (plans (build i ok) r) r = true) ∧
    (g = 17 ∨ g = 18) ∧ (l.width 0).val = 1 ∧ (l.width 3).val = 1 ∧
    ∀ r, score g l (WhirHonestGateTable.all i) (count (WhirHonestGateTable.all i) r) = true

variable {ι α : Type} [Fintype α] (t : Table ι) (keys : Keys α) (route : α → ι)
    (pattern : α → Wiring t.c.m t.claim.n) (payload : Digest → Data t.c.m t.claim.n)

theorem exactScore : score g l t (maximum t route) = true ↔
    ∀ r, score g l t (count t (route (keys.read r))) = true := by
  refine ⟨fun pass r => smaller g l t ((least t keys route _).mp le_rfl r) pass,?_⟩
  intro pass
  have nonempty : Nonempty α := ⟨keys.read (fun _ => 0)⟩
  obtain ⟨j,_,eq⟩ := Finset.exists_mem_eq_sup (s := Finset.univ)
    (Finset.univ_nonempty : (Finset.univ : Finset α).Nonempty) (count t ∘ route)
  obtain ⟨r,rfl⟩ := keys.covers j
  unfold maximum
  rw [eq]
  exact pass r

private theorem merge : ready t route pattern g l = true ↔
    capacity t route pattern = true ∧ 0 < t.c.attempts ∧
    WhirHonestCheckedRoutes.test t.c = true ∧ rows t route pattern = true ∧
    (g = 17 ∨ g = 18) ∧ (l.width 0).val = 1 ∧ (l.width 3).val = 1 ∧
    score g l t (maximum t route) = true := by
  rw [ready,Bool.or_eq_true_iff,short,WhirHonestProfileTable.ready,
    Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,score,Bool.or_eq_true_iff]
  constructor
  · rintro (⟨r,a,b,c,d,e,f,h⟩|⟨r,a,b,c,d,e,f,h⟩)
    · exact ⟨r,a,b,c,d,e,f,.inl h⟩
    · exact ⟨r,a,b,c,d,e,f,.inr h⟩
  · rintro ⟨r,a,b,c,d,e,f,h|h⟩
    · exact .inl ⟨r,a,b,c,d,e,f,h⟩
    · exact .inr ⟨r,a,b,c,d,e,f,h⟩

theorem exactTest : ready t route pattern g l = true ↔
    criterion g l (checked t keys route pattern payload).design := by
  rw [merge,exactScore g l t keys route]
  have room := WhirHonestReachable.exactCapacity t keys route pattern payload
  constructor
  · rintro ⟨capacityOk,a,b,c,d,e,f,h⟩
    have ok := room.mp capacityOk
    exact ⟨ok,a,b,(WhirHonestReachable.exactRows t keys route pattern payload ok).mp c,d,e,f,h⟩
  · rintro ⟨ok,a,b,c,d,e,f,h⟩
    exact ⟨room.mpr ok,a,b,(WhirHonestReachable.exactRows t keys route pattern payload ok).mpr c,
      d,e,f,h⟩

theorem invariant {β ρ : Type} [Fintype β] (u : Table ρ) (other : Keys β)
    (select : β → ρ) (shape : β → Wiring u.c.m u.claim.n) (data : Digest → Data u.c.m u.claim.n)
    (same : (checked t keys route pattern payload).design =
      (checked u other select shape data).design) :
    ready t route pattern g l = ready u select shape g l := by
  apply Bool.eq_iff_iff.mpr
  rw [exactTest g l t keys route pattern payload,same,exactTest g l u other select shape data]

section
variable {β : Type} (choose : Digest → β) (entry : β → ι) (shape : β → Wiring t.c.m t.claim.n)

local instance rangeFinite : Fintype (Set.range choose) := (Set.finite_range choose).fintype

def reference := ready t (fun j : Set.range choose => entry j.val)
  (fun j => shape j.val) g l

theorem exactReference : reference g l t choose entry shape = true ↔
    criterion g l (design t (entry ∘ choose)
      (fun r => WhirHonestWireShape.bind (shape (choose r)) (payload r))) :=
  exactTest g l t (image choose) (fun j => entry j.val) (fun j => shape j.val) payload

end

open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirGoldFour (K)
open WhirHonestQueryBounds (failure)
open InputIndexedOracle (law)

private theorem peak {δ : Type} [Fintype δ] [Nonempty δ] (f : δ → ℕ) :
    ∃ r, ∀ a, f a ≤ f r := by
  obtain ⟨r,_,eq⟩ := Finset.exists_mem_eq_sup (s := Finset.univ)
    (Finset.univ_nonempty : (Finset.univ : Finset δ).Nonempty) f
  exact ⟨r,fun a => (Finset.le_sup (f := f) (Finset.mem_univ a)).trans eq.le⟩

theorem completion {S R : Type} {q : ℕ} (aux : Auxiliary S R q g) (i : Design) (fields : Roots → Fields i.c.index i.c.k) (v : ℕ → K)
    (pass : criterion g l i) :
    ∃ ok : ∀ r, check i r = true,
      law (failure (build i ok) aux l fields v) ≤ 1 / 2^128 := by
  obtain ⟨ok,tries,routes,seed,grind,w0,w3,cost⟩ := pass
  let c := count (WhirHonestGateTable.all i)
  obtain ⟨r,upper⟩ := peak c
  have pass := cost r
  rw [score,Bool.or_eq_true_iff] at pass
  rcases pass with h|h
  · refine ⟨ok,WhirHonestReachedEstimate.calibrated aux l (build i ok) fields v tries routes
      seed grind w0 w3 (c r) (fun a => upper a) ?_⟩
    rw [WhirHonestReachedDraw.formula]
    exact h
  · refine ⟨ok,WhirHonestProfileEstimate.calibrated aux l (build i ok) fields v tries routes
      seed grind w0 w3 (c r) (fun a => upper a) ?_⟩
    rw [WhirHonestCompletionLimit.formula]
    exact h

/-- A byte projection and the exact image of its routing function give the same test. -/
theorem projected {β : Type} (s : Finset (Fin 64)) (choose : (s → InputIndexedOracle.Byte) → β)
    (entry : β → ι) (shape : β → Wiring t.c.m t.claim.n) :
    ready t (entry ∘ choose) (shape ∘ choose) g l =
      reference g l t (choose ∘ (WhirHonestReachable.bytes s).read) entry shape := by
  let data := fun r => WhirHonestWireShape.data (shape (choose ((WhirHonestReachable.bytes s).read r)))
  apply Bool.eq_iff_iff.mpr
  rw [exactTest g l t (WhirHonestReachable.bytes s) _ _ data,
    exactReference g l t data (choose ∘ (WhirHonestReachable.bytes s).read) entry shape]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestMeteredDecision
