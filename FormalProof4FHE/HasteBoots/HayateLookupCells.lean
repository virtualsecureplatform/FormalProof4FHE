module
public import FormalProof4FHE.HasteBoots.HayateLookupRead

@[expose] public section
/-!
# Interpreting a registry read as tuples of public sources

Multiplicities come from the parent. They cannot change the sources,
table or job order, including when a virtual column is selected.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupCells

open HayateGoldSix (K)
open HayateBase (up rows)
open HayateRadix (F)
open HayateBundles (Tuple)
open HayateLookupTables (lo hi first middle)
open HayateLookupRequests (Sources Spec main key direct flag digit combine guard_value plan)
open HayateLookupEntries (lower_iff upper_iff guard_iff first_iff middle_iff last_iff)
open HayateComparison (cell loTable hiTable guardTable firstTable middleTable lastTable)
open HayateMultiplicity (Provided)
open HayateGkr (Data)
open HayatePayload (Stream)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {j n s : ℕ} {I : Type} {xs : Stream} {slot : ℕ}

def Describes (t : Spec s) (a : Sources s I) (u : I) (z : ℕ) (v : List K)
    (allow : List K → Prop) :=
  List.ofFn (fun k => (t.request a).source u k z) = v ∧
    ∀ i, allow (t.table.row i)

theorem supplied {spec : Fin (j+1) → Spec s} {a : Sources s I} {h : j+1 < 2^64}
    {b : Data I j n} (given : Provided (plan spec a h) xs slot b.tasks)
    (i : Fin (j+1)) (u : I) (z : Fin (2^(n+1))) {v : List K} {allow : List K → Prop}
    (eq : Describes (spec i) a u z.val v allow) : cell (b.tasks i) u z v allow := by
  obtain ⟨m,_,ok,e⟩ := given
  rw [← e]
  exact eq

variable (a : Sources 18 I) (u : I) (z : ℕ) (b : Fin 2)

theorem low (i : Fin 4) :
    Describes (main ⟨9*b.val+i.val,by omega⟩) a u z
      [a (digit b ⟨i.val,by omega⟩) u z,a (flag b) u z] loTable := by
  have eq : main ⟨9*b.val+i.val,by omega⟩ =
      direct lo ![digit b ⟨i.val,by omega⟩,flag b] := by fin_cases b <;> fin_cases i <;> rfl
  rw [eq]
  refine ⟨?_,fun j => (lower_iff _).mp ⟨j,rfl⟩⟩
  simp [direct,Spec.request,lo,List.ofFn_succ]

theorem high (i : Fin 4) :
    Describes (main ⟨9*b.val+4+i.val,by omega⟩) a u z
      [a (digit b ⟨4+i.val,by omega⟩) u z] hiTable := by
  have eq : main ⟨9*b.val+4+i.val,by omega⟩ =
      direct hi ![digit b ⟨4+i.val,by omega⟩] := by fin_cases b <;> fin_cases i <;> rfl
  rw [eq]
  refine ⟨?_,fun j => (upper_iff _).mp ⟨j,rfl⟩⟩
  simp [direct,Spec.request,hi,List.ofFn_succ]

theorem guard :
    Describes (main ⟨9*b.val+8,by omega⟩) a u z
      [1020 - a (digit b 4) u z - a (digit b 5) u z -
        a (digit b 6) u z - a (digit b 7) u z + a (flag b) u z] guardTable := by
  have eq : main ⟨9*b.val+8,by omega⟩ =
      ⟨HayateLookupTables.guard,![flag b],some (combine b),by intro; rfl⟩ := by
    fin_cases b <;> rfl
  rw [eq]
  refine ⟨?_,fun j => (guard_iff _).mp ⟨j,rfl⟩⟩
  simp [Spec.request,HayateLookupTables.guard,List.ofFn_succ,guard_value]

def limb (i : Fin 13) : Fin 25 := ⟨i.val,by omega⟩
def borrow (i : Fin 12) : Fin 25 := ⟨13+i.val,by omega⟩

variable (w : Sources 25 I)

theorem initial :
    Describes (key 0) w u z [w (limb 0) u z,w (borrow 0) u z] firstTable := by
  have eq : key 0 = direct first ![limb 0,borrow 0] := rfl
  rw [eq]
  refine ⟨?_,fun j => (first_iff _).mp ⟨j,rfl⟩⟩
  simp [direct,Spec.request,first,List.ofFn_succ]

theorem interior (i : Fin 11) :
    Describes (key i.succ.castSucc) w u z
      [w (limb i.succ.castSucc) u z,w (borrow i.castSucc) u z,w (borrow i.succ) u z]
      (middleTable (i.val+1)) := by
  have eq : key i.succ.castSucc = direct (middle (i.val+1))
      ![limb i.succ.castSucc,borrow i.castSucc,borrow i.succ] := by fin_cases i <;> rfl
  rw [eq]
  refine ⟨?_,fun j => (middle_iff _ _).mp ⟨j,rfl⟩⟩
  simp [direct,Spec.request,middle,List.ofFn_succ]

theorem final :
    Describes (key (Fin.last 12)) w u z
      [w (limb (Fin.last 12)) u z,w (borrow (Fin.last 11)) u z] lastTable := by
  have eq : key (Fin.last 12) =
      direct HayateLookupTables.last ![limb (Fin.last 12),borrow (Fin.last 11)] := rfl
  rw [eq]
  refine ⟨?_,fun j => (last_iff _).mp ⟨j,rfl⟩⟩
  simp [direct,Spec.request,HayateLookupTables.last,List.ofFn_succ]

end
end FormalProof4FHE.HasteBoots.HayateLookupCells
