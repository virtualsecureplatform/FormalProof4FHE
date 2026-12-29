module
public import FormalProof4FHE.HasteBoots.HayateTerminal
public import FormalProof4FHE.HasteBoots.HayateConsistency

@[expose] public section
/-!
# Verifying compact openings using only logged entries

A successful path check reads a finite set of hash inputs. Extending
the partial table preserves the result even if the snapshot used to
define the algebraic word changes. No consistency of unobserved cells
or collision assumption is needed for this implication.
-/
namespace FormalProof4FHE.HasteBoots.HayateRecheck

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open WhirMultiProof (Cache Entry Group Descriptor node group parents run hashLeaves check)
open WhirCacheAgreement (Extends)
open HayateLeaves (Tree Codec Reply)
open HayateRoots (linked)
open HayateSide (Memory)
open HayateConsistency (Log seen)
open HayateDatabase (cache entry)
open HayateInitial (Source)
open HayateTerminal (blocks)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

variable {χ P : Type} (enc : χ ↪ Input) (L : Log χ)

def table : Memory χ := fun x =>
  if h : ∃ y : Digest, ⟨x,y⟩ ∈ L then some h.choose else none

theorem extends_log {d : Memory χ} (h : seen L d) :
    Extends (cache enc (table L)) (cache enc d) := by
  intro k y hy
  obtain ⟨x,rfl,hx⟩ := (entry _ _ _ _).mp hy
  rw [HayateDatabase.atKey]
  unfold table at hx
  split at hx
  · next p => exact (h _ p.choose_spec).trans hx
  contradiction

variable {old final : Cache} (le : Extends old final)
include le

theorem nodes {l : ℕ} {gs : List Group} {ys : List Entry}
    (ok : parents old l gs = some ys) : parents final l gs = some ys := by
  induction gs generalizing ys with
  | nil => exact ok
  | cons g gs ih =>
    obtain ⟨i,p⟩ := g
    cases eq : old (node l i p) with
    | none => simp [parents,eq] at ok
    | some d =>
      cases ht : parents old l gs with
      | none => simp [parents,eq,ht] at ok
      | some tail =>
        simpa [parents,le _ _ eq,ih ht] using
          (show some ((i,d)::tail) = some ys from by simpa [parents,eq,ht] using ok)

theorem path {root : Digest} {h l : ℕ} {xs : List Entry} {aux : List Digest}
    (ok : run old root h l xs aux = true) : run final root h l xs aux = true := by
  induction h generalizing l xs aux with
  | zero => exact ok
  | succ h ih =>
    cases eq : group xs aux with
    | none => simp [run,eq] at ok
    | some pair =>
      obtain ⟨gs,rest⟩ := pair
      cases hp : parents old (l+1) gs with
      | none => simp [run,eq,hp] at ok
      | some ys =>
        simp only [run,eq,hp] at ok
        simpa only [run,eq,nodes le hp] using ih ok

theorem leaves {e : ℕ → P → Input} {v : ℕ → P} {ix : List ℕ} {ds : List Digest}
    (ok : hashLeaves e v old ix = some ds) : hashLeaves e v final ix = some ds := by
  induction ix generalizing ds with
  | nil => exact ok
  | cons i ix ih =>
    cases eq : old (e i (v i)) with
    | none => simp [hashLeaves,eq] at ok
    | some d =>
      cases ht : hashLeaves e v old ix with
      | none => simp [hashLeaves,eq,ht] at ok
      | some tail =>
        simpa [hashLeaves,le _ _ eq,ih ht] using
          (show some (d::tail) = some ds from by simpa [hashLeaves,eq,ht] using ok)

theorem verified {a : Tree} {c : Codec P} {b : ℕ} {ix : List ℕ} {z : Reply P}
    (ok : a.checked c b old ix z) (new : Cache) :
    (Tree.mk new a.root).checked c b final ix z := by
  obtain ⟨ds,hd,hc⟩ := ok
  refine ⟨ds,leaves le hd,?_⟩
  rw [check,Bool.and_eq_true] at hc ⊢
  exact ⟨hc.1,path le hc.2⟩

theorem link {lift : Bool} {ctx commit : Digest} {desc : Descriptor}
    (ok : linked lift ctx commit old desc) : linked lift ctx commit final desc := by
  unfold linked at ok ⊢
  split at ok <;> rename_i h
  · rw [ite_eq_left h]
    exact le _ _ ok
  rw [ite_eq_right h]
  exact ok.imp_right (le _ _)

theorem initial {b r : ℕ} {lift : Bool} {s : Source lift b r} (p : s.Proof) {ix : List ℕ}
    (ok : p.check old ix) : (blocks final p).check final ix :=
  ⟨fun i => link le (ok.links i),fun i => verified le (ok.trees i) final⟩

end
end FormalProof4FHE.HasteBoots.HayateRecheck
