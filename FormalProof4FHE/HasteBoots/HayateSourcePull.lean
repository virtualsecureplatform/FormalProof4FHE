module
public import FormalProof4FHE.HasteBoots.HayateSourceSelection

@[expose] public section
/-!
# Pullbacks at physical slots of decoded requests

For each sought address, locate an actual physical row in the
lookup declaration. This supplies both the normalized scalar weight
identity and the committed word equality needed by the registry.
-/
namespace FormalProof4FHE.HasteBoots.HayateSourcePull

open HayateReadRows (Plan)
open HayateGoldSix (K)
open HayateReadOpening (Entry)
open HayateDeferredOrder (Stage Stages)
open HayateDeferredBytes (Question)
open HayateDeferredLayout (Source)
open HayateDeferredStages (Slot Valid tables queries ntt column stageAt stages at_stage column_read)
open HayateTableAliases (Compatible)
open HayateSourceSelection (Found)
open HayateScalarQuery (Broadcast)
open HayatePullback (Pull)
open HayateScalarPull (pull at_point)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {W : Type} {r d m idx : ℕ} {p : Plan r} {lift : Bool} {u : Source p} {s : Slot u}
    {ys : Fin r → W} {xs : List K} {i : Fin p.count}

def Covers (entry : Entry r) (ys : Fin r → W) (x : List K) (i : Fin r) :=
  ∃ f : Pull entry.1.terms entry.1.queries entry.1.width,
    ys (entry.2.addr f.slot) = ys i ∧ f.matchesAt entry.2 x

def Has (t : Stage p) (ys : Fin r → W) (x : Fin r) :=
  ∃ b : Fin t.numRows, ys (t.address b) = ys x

theorem match_at (ok : Compatible p ys) (t : Stage p) (a : Fin t.columns.length)
    (same : p.layout.commit t.columns[a.val].table = p.layout.commit i)
    (sz : p.layout.rows t.columns[a.val].table = p.layout.rows i) (j : Fin (p.layout.rows i)) :
    Has t ys (p.global i j) := by
  let k : Fin (t.physical a) := j.cast sz.symm
  exact ⟨t.slot a k,(congrArg ys (t.address_slot a k)).trans (ok _ _ same sz k j rfl)⟩

theorem matched (ok : Compatible p ys) (h : Valid u lift) (found : Found (h.stage s) idx i)
    (j : Fin (p.layout.rows i)) : Has (stageAt u s (h.stage s)) ys (p.global i j) := by
  obtain ⟨a,_,eq,sz⟩ := found
  have sent := (column_read u s (h.stage s) a).1
  obtain ⟨lt,read⟩ := List.getElem?_eq_some_iff.mp sent
  exact match_at ok _ ⟨a.val,lt⟩ (by simpa only [read] using eq)
    (by simpa only [read] using sz) j

variable {q : Question}

theorem slot (a : Stages p) {t : Stage p} {x : Fin r}
    (sent : a[m]? = some t) (found : Has t ys x)
    (query : t.queries[0]? = some q) (plain : t.transform = false)
    (form : Broadcast q xs) (min : 4 ≤ d) (size : d ≤ xs.length) :
    Covers (a.entry d) ys (xs.take d) x := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp sent
  obtain ⟨b,eq⟩ := found
  let j : Fin a.length := ⟨m,lt⟩
  exact ⟨pull a.qmax (a.slot j b),(congrArg ys (a.address d j b).2).trans eq,
    at_point a j b form min size query plain⟩

theorem covers (ok : Compatible p ys) (h : Valid u lift) (found : Found (h.stage s) idx i)
    (j : Fin (p.layout.rows i)) (query : (queries u s).val = [q]) (plain : (ntt u s).isSome = false)
    (form : Broadcast q xs) (min : 4 ≤ d) (size : d ≤ xs.length) :
    Covers ((stages u h).entry d) ys (xs.take d) (p.global i j) :=
  slot _ (at_stage u h s) (matched ok h found j)
    (by change (queries u s).val[0]? = _; rw [query]; rfl) plain form min size

end
end FormalProof4FHE.HasteBoots.HayateSourcePull
