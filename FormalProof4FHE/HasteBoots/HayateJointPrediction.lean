module
public import FormalProof4FHE.HasteBoots.HayateJointEarly
public import FormalProof4FHE.HasteBoots.HayateJointOrder

@[expose] public section
/-! The joint witness check enforced by both direct verifiers
lets the first slot stand for the whole witness group. The no-borrow
case has a separate proof and requires no group check. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign NativeFields
open NativeRootMessage (Digest)
open WhirTableSlots (Tables)
open HayateSide (Memory)
open HayateConsistency (Log seen)
open HayateDatabase (cache)
open Wire.Replay.Honest (Stored tree root)
open HayateGoldSix (K)
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

variable {X : Type} {enc : X ↪ Bytes} {log : Log X} {d : Memory X}
    {a : Setup} {i : Fin 6} {t cap r : ℕ} {H : Hash}

namespace Early.Preview
open WhirMultiProof (Cache Collision)
open HayateDatabase (Probe)
open Directory (describes)
variable {p : Preview t} {b : Registry} {l : Layout r}
    {u : Tables t} {ok : WhirTableSlots.Valid u cap} {fit : cap < 2^64}

open Directory (group shape resolved)
open HayateDelayed (Plan)
open HayateJointOrder (Witness)

def full (c : Fin t → Digest) : Preview t := ⟨c,fun _ => none⟩

def delayed (e : HayateDelayed.Plan) (c : Fin t → Digest) : Preview t :=
  ⟨c ∘ e.anchor,fun j =>
    if j.val < e.early + e.keys then none else some (Fin.ofNat _ (j.val - e.keys))⟩

theorem reveal {e : HayateDelayed.Plan} {c y : Fin t → Digest} (pos : 0 < e.early)
    (h : ∀ j : Fin t, j.val < e.early + e.keys → c j = y j) :
    delayed e c = delayed e y := by
  have eq : c ∘ e.anchor = y ∘ e.anchor := by
    funext j
    exact h _ ((HayateJointOrder.known e j).resolve_right (by omega))
  simp only [delayed,eq]

theorem entry (h : resolved u ok fit b) (j : Fin t) :
    Bound b (u.commit j) (shape u ok fit (group u j)) (u.desc j).slot ∧
      describes (shape u ok fit (group u j)) (u.desc j).slot u.ctx (u.desc j) (u.rows j) := by
  obtain ⟨x,k,hx,dx⟩ := Directory.details h j
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((Directory.bound_table _ _ _ h j).symm.trans hx))
  refine ⟨?_,dx⟩
  obtain ⟨⟨g,s⟩,rfl⟩ := (Directory.owner_bijective u ok).surjective j
  rw [Directory.owner_group]
  exact h g s

theorem ready (h : resolved u ok fit b) : (full u.commit).names b u := by
  intro j
  exact ⟨_,_,(entry h j).1,(entry h j).2⟩

variable {e : HayateDelayed.Plan} {late : ℕ}

theorem group_anchor (pos : 0 < e.early) (w : Witness e late u.desc)
    (j : Fin t) : group u (e.anchor j) = group u j := by
  by_cases early : j.val < e.early + e.keys
  · simp only [HayateDelayed.Plan.anchor,ite_eq_left early]
  obtain ⟨size,root,order⟩ := w
  have z : (e.anchor j).val < e.early := by
    rw [HayateDelayed.Plan.anchor,ite_eq_right early]
    exact pos
  obtain ⟨a,_,c⟩ := order _ (.inl z)
  obtain ⟨f,_,g⟩ := order j (.inr (Nat.le_of_not_lt early))
  apply Fin.ext
  apply (WhirTableSlots.shared _ _ _).mpr
  have more : e.early + late ≠ 1 := by omega
  simp only [WhirTableSlots.key,WhirTableSlots.count,c,g,ite_eq_right more,a,f]

theorem cover (h : resolved u ok fit b) (pos : 0 < e.early) (w : Witness e late u.desc) :
    (delayed e u.commit).names b u := by
  intro j
  have hx := (entry h (e.anchor j)).1
  rw [group_anchor pos w] at hx
  refine ⟨_,_,hx,?_⟩
  have eq : ((delayed e u.commit).slot j).getD (u.desc (e.anchor j)).slot = (u.desc j).slot := by
    have joined := congrArg WhirMultiProof.Descriptor.slot (HayateJointOrder.joined e late _ pos w j)
    simp only [delayed,HayateDelayed.Plan.replace] at joined ⊢
    by_cases h : j.val < e.early + e.keys
    · rw [ite_eq_left h] at joined ⊢
      exact joined
    · rw [ite_eq_right h] at joined ⊢
      exact joined
  rw [eq]
  exact (entry h j).2

theorem visible (h : resolved u ok fit b) (pos : 0 < e.early)
    (size : t = e.early + e.keys + late) (w : 0 < late → Witness e late u.desc) :
    (delayed e u.commit).names b u := by
  by_cases nonzero : 0 < late
  · exact cover h pos (w nonzero)
  have eq : delayed e u.commit = full u.commit := by
    have a : u.commit ∘ e.anchor = u.commit := by
      funext j
      simp only [Function.comp_apply,HayateDelayed.Plan.anchor,ite_eq_left (show j.val < e.early + e.keys by omega)]
    have f (j : Fin t) : j.val < e.early + e.keys := by omega
    simp only [delayed,full,a,ite_eq_left (f _)]
  rw [eq]
  exact ready h

end Early.Preview

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
