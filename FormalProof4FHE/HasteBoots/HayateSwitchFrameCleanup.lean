module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameSite

@[expose] public section
/-! A cleanup path reaching a true return already had true in slot
zero. Follow both outcomes of every cleanup flag, including the drops.
The auxiliary state also passes through unchanged. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
open Service
variable {H : Type} {srv : Service X H} {a : Args X} {h t : H}
variable {m n : Locals X H} {pc yes no : Nat}

def Cleanup (srv : Service X H) (pc : Nat) :=
  ∀ m t, accepts srv.vm pc m t → m.slots 0 = .flag true ∧ m.state = t

theorem Cleanup.exit : Cleanup srv 16 := by
  intro m t run
  have eq : follow srv.vm 16 m 1 = .returned (m.slots 0) m.state := rfl
  have done := can_continue run 1
  rw [eq,Machine.returned_iff] at done
  exact done

theorem Cleanup.linear (k : Nat) (tail : Cleanup srv yes)
    (step : ∀ m, follow srv.vm pc m k = .atBlock yes (after srv.vm pc m k))
    (same : ∀ m, let n := after srv.vm pc m k
      n.slots 0 = m.slots 0 ∧ n.state = m.state) :
    Cleanup srv pc := by
  intro m t run
  obtain ⟨val,st⟩ := tail _ _ ((along k (step m)).mp run)
  exact ⟨(same m).1.symm.trans val,(same m).2.symm.trans st⟩

def testCell (cell : Cell X) (m : Locals X H) (yes no : Nat) : Progress X H :=
  match cell with
  | .flag b => .atBlock (if b then yes else no) m
  | _ => .stopped

theorem test_cases {cell : Cell X} (run : accepts srv.vm pc m t)
    (step : follow srv.vm pc m 1 = testCell cell n yes no) :
    (cell = .flag true ∧ accepts srv.vm yes n t) ∨
      (cell = .flag false ∧ accepts srv.vm no n t) := by
  have ok := can_continue run 1
  rw [step] at ok
  cases cell <;> try exact False.elim (cannot_stop (srv := srv) ok)
  rename_i b
  cases b
  · exact Or.inr ⟨rfl,ok⟩
  exact Or.inl ⟨rfl,ok⟩

theorem Cleanup.test (slot : Nat) (a : Cleanup srv yes) (b : Cleanup srv no)
    (step : ∀ m, follow srv.vm pc m 1 = testCell (m.slots slot) (before srv.vm pc m) yes no)
    (same : ∀ m, (before srv.vm pc m).slots 0 = m.slots 0) : Cleanup srv pc := by
  intro m t run
  have st : (before srv.vm pc m).state = m.state := by
    unfold before
    split <;> rfl
  rw [← same m,← st]
  rcases test_cases run (step m) with ⟨_,left⟩ | ⟨_,right⟩
  · exact a _ _ left
  exact b _ _ right

theorem Cleanup.endpoints : Cleanup srv 135 ∧ Cleanup srv 186 ∧ Cleanup srv 210 := by
  have a : Cleanup srv 151 := linear 1 exit (fun _ => rfl) (fun _ => ⟨rfl,rfl⟩)
  have b : Cleanup srv 150 := linear 1 a (fun _ => rfl) (fun _ => ⟨rfl,rfl⟩)
  have c : Cleanup srv 147 := test 326 b a (fun _ => rfl) (fun _ => rfl)
  have d : Cleanup srv 144 := linear 1 c (fun _ => rfl) (fun _ => ⟨rfl,rfl⟩)
  have e : Cleanup srv 143 := linear 1 d (fun _ => rfl) (fun _ => ⟨rfl,rfl⟩)
  have f : Cleanup srv 140 := test 325 e d (fun _ => rfl) (fun _ => rfl)
  have g : Cleanup srv 138 := linear 1 f (fun _ => rfl) (fun _ => ⟨rfl,rfl⟩)
  have j : Cleanup srv 137 := linear 1 g (fun _ => rfl) (fun _ => ⟨rfl,rfl⟩)
  have k : Cleanup srv 135 := test 324 j g (fun _ => rfl) (fun _ => rfl)
  have l : Cleanup srv 186 := linear 2 k (fun _ => rfl) (fun _ => ⟨rfl,rfl⟩)
  exact ⟨k,l,linear 1 l (fun _ => rfl) (fun _ => ⟨rfl,rfl⟩)⟩

theorem Cleanup.failure (k : Nat) (tail : Cleanup srv yes)
    (step : follow srv.vm pc m k = .atBlock yes (after srv.vm pc m k))
    (bad : (after srv.vm pc m k).slots 0 = .flag false) :
    ¬accepts srv.vm pc m t := by
  intro run
  have h := (tail _ _ ((along k step).mp run)).1
  rw [bad] at h
  cases h

theorem no_auth : ¬accepts srv.vm 133 m t :=
  Cleanup.failure 1 Cleanup.endpoints.1 rfl rfl

theorem no_values : ¬accepts srv.vm 146 m t :=
  Cleanup.failure 1 Cleanup.endpoints.1 rfl rfl

theorem no_weight : ¬accepts srv.vm 178 m t :=
  Cleanup.failure 2 Cleanup.endpoints.2.1 rfl rfl

theorem no_point : ¬accepts srv.vm 227 m t :=
  Cleanup.failure 2 Cleanup.endpoints.2.1 rfl rfl

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
