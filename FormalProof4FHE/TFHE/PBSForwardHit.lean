module
public import FormalProof4FHE.TFHE.PBSForwardRetained
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Forward
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
open Merge (Frame)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)
variable (os : List Op) (o : Op) (W : SwitchMasks)
local notation "v₀" => logic v os
local notation "g₀" => Hybrid.run t k f os W

/-- Only the queries up to and including the first failed output
must have unit pivots. All later queries are unrestricted. -/
def clean :=
  History.independent ((Stopped.trace t d k v f W os).map Prod.fst)

def hit := Hybrid.fails t d k v f os W ∧ clean t d k v f os W

def miss (g : Registers) (y : Frame) :=
  ¬Hybrid.right d k (Hybrid.update v₀ o) (Hybrid.next t k g y) 0

def crossing :=
  ready d k v os o g₀ ∧ miss t d k v os o g₀ (Hybrid.frame t k g₀ o W)

theorem past (h : ¬Hybrid.fails t d k v f os W) :
    (Stopped.trace t d k v f W os).map Prod.fst = requests os g₀ := by
  induction os with
  | nil => rfl
  | cons a ps ih =>
    have hx := (not_or.mp (mt (Stopped.cons t d k v f W ps a).mpr h)).1
    rw [Stopped.trace,ite_eq_right hx,List.map_cons,ih hx,Hybrid.run_cons,requests]
    rfl

theorem complete (h : free os g₀) : clean t d k v f os W := by
  induction os with
  | nil => trivial
  | cons a ps ih =>
    rw [Hybrid.run_cons,next_free] at h
    rw [clean,Stopped.trace]
    split
    · exact ih h.2
    next hx =>
      rw [List.map_cons,past t d k v f ps W hx,History.independent]
      exact h

theorem payment_step :
    flag (hit t d k v f (o::os) W) =
      flag (hit t d k v f os W) + flag (crossing t d k v f os o W) := by
  by_cases h : Hybrid.fails t d k v f os W
  · have he : ¬crossing t d k v f os o W := fun hc => hc.1.1.1 h
    rw [flag_false he,add_zero,hit,hit,Stopped.cons,clean,Stopped.trace,ite_eq_left h,clean,
      or_iff_left_of_imp (fun _ => h)]
  have he : hit t d k v f (o::os) W ↔ crossing t d k v f os o W := by
    rw [hit,Stopped.cons,or_iff_right h,clean,Stopped.trace,ite_eq_right h,List.map_cons,
      past t d k v f os W h,History.independent]
    exact ⟨fun hx => ⟨⟨⟨h,hx.2.2⟩,hx.2.1⟩,hx.1⟩,fun hx => ⟨hx.2,hx.1.2,hx.1.1.2⟩⟩
  rw [he,flag_false (show ¬hit t d k v f os W from fun hx => h hx.1),zero_add]

theorem stop_iff (tail : List Op) (g : Registers) (hg : eligible os o g) :
    Hybrid.stop t d k v₀ g o tail W ↔ miss t d k v os o g (Hybrid.frame t k g o W) := by
  have ha := enabled os o g hg
  exact ⟨fun h hh => h.1 ⟨ha,hh⟩,fun h =>
    ⟨fun hx => h hx.2,(Hybrid.split t d k v₀ g tail o W).mpr (Or.inl h)⟩⟩

def debit (tail : List Op) :=
  Hybrid.weight t d k v f os (fun g =>
    flag (free os g ∧ eligible os o g) * Hybrid.charge t d k v₀ g o tail)

theorem cost (tail : List Op) :
    (𝔼 V, flag (crossing t d k v f os o V)) = debit t d k v f os o tail := by
  let p := fun (g : Registers) y => flag (miss t d k v os o g y)
  let q := fun g => flag (eligible os o g) * Hybrid.charge t d k v₀ g o tail
  have hx : (𝔼 V, flag (crossing t d k v f os o V)) = retained t d k v f os q := by
    have he := exchange t k f os o (ready d k v os o) (fun _ h => h.2) p
    simp only [crossing,Stopped.both]
    refine he.trans ?_
    apply Finset.expect_congr rfl
    intro V _
    simp only [ready,Stopped.both,q,mul_assoc]
    by_cases h : eligible os o (Hybrid.run t k f os V)
    · simp only [p,Hybrid.charge,stop_iff t d k v os o _ tail _ h]
    rw [flag_false h,zero_mul,zero_mul]
  rw [hx,equal]
  simp only [q,debit,Stopped.both,mul_assoc]

theorem debit_le (tail : List Op) :
    debit t d k v f os o tail ≤ Hybrid.costAt t d k v f os o tail := by
  refine Hybrid.monotone t d k v f os fun g => ?_
  exact mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => flag_nonneg _)
    ((monoFlag (b := True) fun _ => trivial).trans_eq (flag_true trivial))
end Circuit.Forward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
