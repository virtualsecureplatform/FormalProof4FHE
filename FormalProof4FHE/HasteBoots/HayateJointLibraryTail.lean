module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryChild

@[expose] public section
/-! The remaining roots and extension rounds are aligned
at the same vector index. The corresponding stage is one further on. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
open HayateDesign NativeFields
open HayateGoldSix (K)
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Library.JointVM (Inputs Work)
open Model (P Slot Atom stageAt fields digest round elements vector points pair)
set_option maxRecDepth 36000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Library.Release
variable {a : Setup} {j k : Fin 6} {n i d : ℕ} {w : Fin 1024}
    {c : Vectors.Claim w} {u : Vectors.Authentication}
    {h t : Cursor} {api : Backend} {f : Feed} {rest : SetupTail} {role : Bool}

open Model (Config)
variable {cfg : Config a} {b : Inputs (Atom a)} {v : View (P a j)}
    {x : Rust.Round} {layer : ℕ} {y : (P a j).Col → K} {ids : (P a j).Draws}
    {o : Outcome} {s r : Site (Atom a) Cursor}

variable {rs : List Digest} {root next : Digest} {xx : Rust.Round}
    {xs : List Rust.Round} {last : List Sextic}

structure Tail (b : Inputs (Atom a)) (i : ℕ) (rs : List Digest)
    (xs : List Rust.Round) (last : List Sextic) : Prop where
  rootCount : b.roots.len = i + rs.length
  roundCount : b.size = i + xs.length
  roots : ∀ n d, rs[n]? = some d → b.roots.get (i+n) = Model.digest d
  rounds : ∀ n x, xs[n]? = some x → b.round (i+n) = Model.round x
  table : b.last = Model.fields last

theorem Tail.here (z : Tail b i rs (x::xs) last) : b.round i = Model.round x := z.rounds 0 x rfl

theorem Tail.key (z : Tail b i (next::rs) xs last) : b.roots.get i = Model.digest next :=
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


theorem whole (a : Setup) (role : Bool) (rest : SetupTail) (api : Backend)
    (c : Vectors.Claim w) (u : Vectors.Authentication) :
    Tail (load a role rest api c u) 0 u.roots.val u.extensions.val u.finalTable.val := by
  constructor
  · exact (Nat.zero_add _).symm
  · exact (Nat.zero_add _).symm
  · intro n r eq
    rw [Nat.zero_add]
    exact ofList_get _ _ eq
  · intro n v eq
    rw [Nat.zero_add]
    simp only [load,eq,Option.getD_some]
  · rfl

theorem Tail.split (ok : Valid b) (lt : i < b.links) (t : Tail b i rs xs last) :
    ∃ next rs' y ys, rs = next::rs' ∧ xs = y::ys := by
  have len := ok.length
  have h₁ := t.rootCount
  have h₂ := t.roundCount
  cases rs with
  | nil => simp only [List.length_nil] at h₁; omega
  | cons r rs =>
    cases xs with
    | nil => simp only [List.length_nil] at h₂; omega
    | cons y ys => exact ⟨r,rs,y,ys,rfl,rfl⟩

theorem Valid.counts (ok : Valid b) (lt : i < b.links)
    (stage : b.stage (i+1) = stageAt a j) (here : b.round i = Model.round x) :
    x.answers.val.length = 2^(P a j).d * (P a j).t ∧ x.polys.val.length = (P a j).d := by
  have small : ∀ k : Fin 6, 2^(P a k).d * (P a k).t < 2^64 := by
    simp only [P,plan]
    decide +kernel
  have lim : b.limit = b.links := by rw [Inputs.limit,ok.length.1,min_self]
  have eq := ok.checked.2.2.2.2.2.2 i (by rwa [lim])
  rw [Inputs.checkAt,Nat.add_comm 1,stage,here] at eq
  simp only [stageAt,Model.round,Nat.log2_two_pow] at eq
  rw [Nat.mul_comm,Nat.mod_eq_of_lt (small j)] at eq
  exact eq

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
