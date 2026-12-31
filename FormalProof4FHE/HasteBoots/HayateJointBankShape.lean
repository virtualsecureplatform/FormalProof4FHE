module
public import FormalProof4FHE.HasteBoots.HayateJointBankPublic

@[expose] public section
/-! A checked group with the public shape has uniform table heights.
Consequently each slot's physical offset is fixed even if its table moved. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign NativeFields
open NativeRootMessage (Digest)
open WhirTableSlots (Tables)
open HayateSide (Memory)
open HayateConsistency (Log seen)
open HayateAffine (Public)
open WhirMultiProof (Raw)
open Directory (Group Slot height width counts shape owner layout)
open HayateLocations (Version)
set_option maxRecDepth 23000
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 1024

namespace PublicRows
variable {X : Type} {enc : X ↪ Bytes} {log : Log X} {d : Memory X}
    {a : Setup} {i : Fin 6} {t cap r m b : ℕ} {H : Hash} {db : Registry}
    {u : Tables t} {ok : WhirTableSlots.Valid u cap} {fit : cap < 2^64}
    {pub : Public (∑ j, u.rows j)}

namespace Bank
variable (p : Bank i m b) {g : Group u} {x : ℕ → Goldilocks}

theorem lengths (eq : shape u ok fit g = p.header a H) :
    WhirTableSlots.count u (Directory.rep u g) = m ∧
    ∀ s, height u ok g s = b := by
  have h : counts u ok fit g = p.sizes := congrArg Shape.counts eq
  refine ⟨?_,?_⟩
  · simpa only [counts,List.length_ofFn,sizes,List.length_replicate] using congrArg List.length h
  intro s
  let y : Raw := ⟨height u ok g s,(ok.sizes _).2.trans_lt fit⟩
  have mem : y ∈ counts u ok fit g := List.mem_ofFn.mpr ⟨s,rfl⟩
  rw [h,sizes] at mem
  exact congrArg Fin.val (List.mem_replicate.mp mem).2

theorem extent (eq : shape u ok fit g = p.header a H) : (layout u ok).width g = m*b := by
  obtain ⟨size,uniform⟩ := p.lengths eq
  change width u ok g = _
  simp only [width,uniform,sum_const,card_univ,Fintype.card_fin,size,smul_eq_mul]

theorem position (eq : shape u ok fit g = p.header a H)
    (s : Fin (WhirTableSlots.count u (Directory.rep u g))) (j : Fin (height u ok g s)) :
    (finSigmaFinEquiv (n := height u ok g) ⟨s,j⟩).val = s.val*b+j.val := by
  rw [finSigmaFinEquiv_apply]
  simp only [(p.lengths eq).2,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

def marked (a : Setup) (H : Hash) (u : Tables t) (row : Fin (∑ j, u.rows j))
    (x : ℕ → Goldilocks) :=
  ∃ (tab : Fin t) (j : Fin (u.rows tab)) (idx : Fin m),
    row.val = WhirTableRows.offset u.rows tab + j.val ∧
    u.commit tab = p.tags a H idx ∧
    ∀ r : Fin (m*b), r.val = idx.val*b+j.val → x = p.words r

def labels (a : Setup) (H : Hash) (u : Tables t) (pub : Public (∑ j, u.rows j)) :=
  ∀ row x, pub row = some x → p.marked a H u row x

end Bank

end PublicRows

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
