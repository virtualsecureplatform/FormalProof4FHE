module
public import FormalProof4FHE.TFHE.PBSProfileFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
variable {n d : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles)

def seen {Ω Y : Type} (L : List Step) (P : Step → Ω → Prop)
    (f : Step → Ω → Y) (B : Y → Prop) (v : Ω) :=
  ∃ j ∈ L, P j v ∧ B (f j v)

def address (j : Step) := Address.actual bits t j.1 j.2

abbrev Trace := Bool × Bool × Transport.Observation

def rotation (j : Step) (v : Batch (n+1)) (u : Vector) : Trace :=
  (logic (Shared.Circuit.source bits) j.1 j.2.1,
   logic (Shared.Circuit.source bits) j.1 j.2.2,Transport.observe v u)

def readout (j : Step) (v : Batch (n+1)) : Trace :=
  rotation bits j v (Transport.view bits t j.1 j.2 v)

def alarm (d : ℕ) (y : Trace) :=
  ¬exceptional y.2.2.1 ∧ ∃ u, Transport.angles u = y.2.2.2.2.2 ∧
    Coupled.possible (secret y.2.2.1) t y.2.2.2.1 y.2.2.2.2.1 y.1 y.2.1 u d

theorem alarm_iff (d : ℕ) (j : Step) (v : Batch (n+1)) (u : Vector) :
    alarm t d (rotation bits j v u) ↔
      Transport.adverse t (logic (Shared.Circuit.source bits) j.1 j.2.1)
        (logic (Shared.Circuit.source bits) j.1 j.2.2) d v u := by
  constructor
  · rintro ⟨hk,r,hr,hp⟩
    refine Transport.observe_eq _ _ _ _ v v r u ?_ ⟨hk,hp⟩
    change Transport.angles r = Transport.angles u at hr
    rw [Transport.observe,Transport.observe,hr]
  exact fun h => ⟨h.1,u,rfl,h.2⟩

def report (d : ℕ) (os : List Op) (v : Batch (n+1)) :=
  seen (steps os) (first bits t) (address bits t) (Address.alert d) v ∨
  seen (steps os) (first bits t) (readout bits t) (alarm t d) v

theorem witness (hd : 42 ≤ d) (he : d ≤ 256) (os : List Op) (v : Batch (n+1))
    (h : Radius.missed bits t d v os) (hb : ¬ Radius.base os v) :
    report bits t d os v := by
  induction os with
  | nil => exact False.elim h
  | cons o os ih =>
    obtain ⟨hk,hi⟩ := not_or.mp hb
    have hu := not_not.mp hi
    by_cases hp : Radius.missed bits t d v os
    · rcases ih hp (not_or.mpr ⟨hk,not_not.mpr hu.1⟩) with
        ⟨j,hj,h₁,h₂⟩ | ⟨j,hj,h₁,h₂⟩
      · exact Or.inl ⟨j,List.mem_cons_of_mem _ hj,h₁,h₂⟩
      · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,h₁,h₂⟩
    have hf := Radius.first bits t hd he v os o hp h hu
    have hn := novel bits t v os o hp hf.2.2
    by_cases hw : Transport.near bits t os o v
    · exact Or.inr ⟨(os,o),List.mem_cons_self,hn,(alarm_iff bits t d (os,o) v _).mpr
        (Transport.actual bits t os o d v ⟨hk,hf,hw⟩)⟩
    exact Or.inl ⟨(os,o),List.mem_cons_self,hn,Address.detect bits t os o d v
      ⟨Radius.read_ok bits t hd he v os hp o.1 hu.2.1,
       Radius.read_ok bits t hd he v os hp o.2 hu.2.2,hw⟩⟩
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
