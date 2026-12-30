module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameEngine

@[expose] public section
/-! Relate the remaining submitted lists to iterator offsets in the
unchanged Rust inputs. Advancing a layer consumes exactly one root and
one round. The bounds are derived from preflight. -/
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

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
variable {c : Config a} {b : Args (Atom a)} {i : ℕ} {h t : Cursor}
variable {rs : List Digest} {root next : Digest} {x u : Rust.Round}
    {xs : List Rust.Round} {last : List Sextic}

def round (x : Rust.Round) : Round (Atom a) :=
  ⟨fields x.answers.val,ofList (fun xy => .vector 2 (pair xy)) x.polys.val,
    .custom (.opening (Serialize.opening x))⟩

structure Valid (b : Args (Atom a)) : Prop where
  checked : b.checked
  narrow : b.links+1 < 2^64
  roots : b.roots.len = b.links

structure Tail (b : Args (Atom a)) (i : ℕ) (rs : List Digest)
    (xs : List Rust.Round) (last : List Sextic) : Prop where
  rootCount : b.roots.len = i + rs.length
  roundCount : b.size = i + xs.length
  roots : ∀ n d, rs[n]? = some d → b.roots.get (i+n) = digest d
  rounds : ∀ n x, xs[n]? = some x → b.round (i+n) = round x
  table : b.last = fields last

theorem valid {arg : Rust.Public} {pf : Rust.Proof} {api : Backend} {rest : SetupTail}
    (ok : (load arg pf (inputs (a := a) api rest arg)).checked) :
    Valid (load arg pf (inputs (a := a) api rest arg)) := by
  refine ⟨ok,?_,ok.2.2.2.1.trans ?_⟩
  · change links arg.role + 1 < 2^64
    cases arg.role <;> decide
  change (links arg.role+1+2^64-1)%2^64 = links arg.role
  cases arg.role <;> decide

theorem whole (arg : Rust.Public) (pf : Rust.Proof) (api : Backend) (rest : SetupTail) :
    Tail (load arg pf (inputs (a := a) api rest arg)) 0 pf.roots.val pf.rounds.val pf.table.val := by
  constructor
  · exact (Nat.zero_add _).symm
  · exact (Nat.zero_add _).symm
  · intro n r eq
    rw [Nat.zero_add]
    exact ofList_get _ _ eq
  · intro n v eq
    rw [Nat.zero_add]
    simp only [load,eq,Option.getD_some]
    rfl
  · rfl

theorem Tail.here (z : Tail b i rs (x::xs) last) : b.round i = round x := z.rounds 0 x rfl

theorem Tail.key (z : Tail b i (next::rs) xs last) : b.roots.get i = digest next :=
  z.roots 0 next rfl

theorem Tail.more (z : Tail b i (next::rs) (x::xs) last) :
    Tail b (i+1) rs xs last := by
  refine ⟨?_,?_,?_,?_,z.table⟩
  · rw [z.rootCount,List.length_cons]; omega
  · rw [z.roundCount,List.length_cons]; omega
  · intro n r e
    rw [show i+1+n = i+(n+1) by omega]
    exact z.roots (n+1) r e
  · intro n u e
    rw [show i+1+n = i+(n+1) by omega]
    exact z.rounds (n+1) u e

theorem Valid.limit (z : Valid b) : b.limit = b.links+1 := by
  rw [Args.limit,z.checked.2.2.1,min_self]

theorem Valid.polyCount (z : Valid b) (step : i < b.links)
    (layer : b.stage (i+1) = stageAt a k) :
    (b.polys i).len = (P a k).d := by
  have actual := (z.checked.2.2.2.2.2 (i+1) (by omega)).2
  rw [Args.polySize,ite_eq_right (by omega : i+1 ≠ 0),layer] at actual
  simpa only [Args.polys,stageAt,Nat.log2_two_pow] using actual


theorem Valid.answerCount (z : Valid b) (lt : i < b.links+1)
    (stage : b.stage i = stageAt a j) (here : b.round i = round x) :
    x.answers.val.length = 2^(P a j).d * (P a j).t := by
  have small : ∀ k : Fin 6, 2^(P a k).d * (P a k).t < 2^64 := by
    simp only [P,plan]
    decide +kernel
  have eq := (z.checked.2.2.2.2.2 i lt).1
  rw [Args.answerSize,stage,here] at eq
  exact eq.trans (Nat.mod_eq_of_lt (small j))

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
