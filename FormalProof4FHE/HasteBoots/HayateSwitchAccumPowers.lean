module
public import FormalProof4FHE.HasteBoots.HayateSwitchAccumInner

@[expose] public section
/-! Both iterator loops of Claims::powers. Flat concatenation of the
visited windows gives exactly the geometric list of Encoding.columns. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Accum
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}


def portion {α : Type} (f : Fin n → α) (k : ℕ) := (List.ofFn f).take k

theorem portion_zero {α : Type} (f : Fin n → α) : portion f 0 = [] := rfl

theorem portion_step {α : Type} (f : Fin n → α) (i : Fin n) :
    portion f (i.val+1) = portion f i.val ++ [f i] := by
  rw [portion,List.take_succ_eq_append_getElem (by simp),List.getElem_ofFn]
  rfl

theorem portion_full {α : Type} (f : Fin n → α) : portion f n = List.ofFn f :=
  List.take_of_length_le (by simp)

namespace Input

variable (s : Input p) (i : s.Rank) (us : Powers)

theorem inner_steps (ok : Orbit.Fits s.enc) (n : ℕ) (le : n ≤ s.enc.width) :
    Path (s.inner i us 0) (6*n) (s.inner i (us ++ portion (s.term i) n) n) := by
  induction n with
  | zero =>
    rw [portion_zero,List.append_nil]
    exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ n ih =>
    have eq : portion (s.term i) (n+1) = portion (s.term i) n ++ [s.term i ⟨n,le⟩] :=
      portion_step (s.term i) ⟨n,le⟩
    rw [Nat.mul_succ,eq,← List.append_assoc]
    exact (ih (Nat.le_of_succ_le le)).trans (s.inner_step i _ ⟨n,le⟩ ok)

theorem last_weight : Path (s.inner i us s.enc.width) 3 (s.atLoop (i.val+1) us) := by
  let e := s.inner i us s.enc.width 23 [(42,.absent)]
  have step : Path (s.inner i us s.enc.width) 1 e := by
    intro b
    let m := (s.inner i us s.enc.width).before (vm p) Code.powers b 0
    let n := s.enc.width
    change Code.Entry.has _ (Code.resume 42 23 (if n < n then
      some (.present (s.pairs i n),m.write 41 (.iter n (s.pairs i) (n+1)))
      else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact step.trans (k := 2) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def cost := 9+6*s.enc.width+3

theorem visit (ok : Orbit.Fits s.enc) :
    Path (s.atLoop i us) s.cost (s.atLoop (i.val+1) (us ++ s.powers i)) := by
  have path := ((s.start_inner i us ok).trans
    (s.inner_steps i _ ok _ le_rfl)).trans (s.last_weight i _)
  rw [portion_full,List.append_assoc,List.singleton_append] at path
  exact path

theorem visits (ok : Orbit.Fits s.enc) (n : ℕ) (le : n ≤ s.S.card) :
    Path (s.atLoop 0 us) (s.cost*n) (s.atLoop n (us ++ (portion s.powers n).flatten)) := by
  induction n with
  | zero =>
    rw [portion_zero,List.flatten_nil,List.append_nil]
    exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ n ih =>
    have eq : portion s.powers (n+1) = portion s.powers n ++ [s.powers ⟨n,le⟩] :=
      portion_step s.powers ⟨n,le⟩
    rw [Nat.mul_succ,eq,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      ← List.append_assoc]
    exact (ih (Nat.le_of_succ_le le)).trans (s.visit ⟨n,le⟩ _ ok)

theorem finish :
    Code.Total (vm p) Code.powers (s.atLoop s.S.card us) 4 (fun _ r => r = us) := by
  let e := s.atLoop s.S.card us 11 [(19,.absent)]
  have step : Path (s.atLoop s.S.card us) 1 e := by
    intro b
    let m := (s.atLoop s.S.card us).before (vm p) Code.powers b 0
    let n := s.S.card
    change Code.Entry.has _ (Code.resume 19 11 (if n < n then
      some (.present (s.zipped n),m.write 18 (.iter n s.zipped (n+1)))
      else some (.absent,m)))
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  refine Code.Total.after (k := 3) ?_ step le_rfl
  intro b
  exact ⟨(e.before (vm p) Code.powers b 1).slots 0,us,rfl,rfl⟩

end Input

def generate (claims plan coeff closure : V p) (us : Powers) :=
  let count := match claims.field 2 with | .vector n _ => n | _ => 0
  let width := match (plan.field 3).field 0 with | .word n => n-1 | _ => 0
  (Code.eval (sourceVM p) Code.powers (7+(9+6*width+3)*count+4)
    [claims,plan,coeff,closure] us).map Prod.snd

theorem generate_eq (s : Input p) (us : Powers) (ok : Orbit.Fits s.enc) (lt : p.t+1 < 2^64) :
    generate s.claims (view s.enc) s.coeffs (cap s.enc) us =
      some (us ++ s.enc.columns s.ids s.β) := by
  have path := (begin_zip s us lt).trans (s.visits us ok _ le_rfl)
  rw [portion_full,s.flat] at path
  have done := (s.finish _).after path le_rfl
  obtain ⟨v,h,run,hv⟩ := done.use (o := .atBlock 0
    (Code.args [s.claims,view s.enc,s.coeffs,cap s.enc] us)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change (Code.eval (sourceVM p) Code.powers (7+s.cost*s.S.card+4)
    [s.claims,view s.enc,s.coeffs,cap s.enc] us).map Prod.snd = _
  rw [sourceVM_eq]
  unfold Code.eval Code.invoke
  rw [run,hv]
  rfl

end Accum

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
