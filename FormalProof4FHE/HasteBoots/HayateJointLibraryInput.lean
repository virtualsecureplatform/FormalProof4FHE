module
public import FormalProof4FHE.HasteBoots.HayateJointReturn
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameEquivalence
public import FormalProof4FHE.HasteBoots.HayateJointSerialized

@[expose] public section
/-! Specialize the machine's public argument slots to the
library layout. Proof vector lengths come directly from the submitted
vectors. Group rows are the physical permutation returned by resolve. -/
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

def group (l : Layout n) (g : Fin l.groups) : Slot a :=
  .pair (Model.digest (l.root g)) (.vector (l.width g) (fun i =>
    if h : i < l.width g then .word (l.index ⟨g,⟨i,h⟩⟩).val else .empty))

def groups (l : Layout n) : Slice (Atom a) :=
  ⟨l.groups,fun i => if h : i < l.groups then group l ⟨i,h⟩ else .empty⟩

def base (u : Vectors.Authentication) : Slice (Atom a) :=
  ⟨u.base.val.length,fun i =>
    .custom (.opening (u.base.val[i]?.getD Vectors.empty).sparse)⟩

def key (role : Bool) (rest : SetupTail) := setupInput role (rest role)

def initial (role : Bool) (rest : SetupTail) (api : Backend) (c : Vectors.Claim w) : Cursor :=
  ⟨api.hash (key role rest),[key role rest,c.key],[]⟩

def load (a : Setup) (role : Bool) (rest : SetupTail) (api : Backend)
    (c : Vectors.Claim w) (u : Vectors.Authentication) : Inputs (Atom a) where
  links := HayateSwitch.Source.links role
  stage i := stageAt a (stageNumber role i)
  tag := Model.digest (api.hash (key role rest))
  seed := Model.digest (api.hash c.key)
  groups := groups c.layout
  point := fields c.point
  targets := fields c.targets
  answers := fields u.answers.val
  base := base u
  roots := ofList Model.digest u.roots.val
  size := u.extensions.val.length
  round i := Model.round (u.extensions.val[i]?.getD Rust.empty)
  last := fields u.finalTable.val

def lengths (role : Bool) :=
  List.ofFn fun i : Fin (HayateSwitch.Source.links role) =>
    let j := stageNumber role (1+i.val)
    ((stage j).samples * 2^depth j % 2^64,(2^depth j).log2)

def shape (a : Setup) (role : Bool) (c : Vectors.Claim w) (u : Vectors.Authentication) :=
  if role then Vectors.preflight 2 (Verifier.mainTail a) c u
  else Vectors.preflight 0 (.last (P a 1)) c u

theorem tables (a : Setup) :
    Rust.schedule (.last (P a 1)) false = lengths false ∧
    Rust.schedule (Verifier.mainTail a) false = lengths true := by
  simp only [Verifier.mainTail,Rust.schedule,Rust.dimensions,Model.P,plan]
  decide +kernel

theorem one (i : ℕ) :
    (load a role rest api c u).checkAt i ↔
      (u.extensions.val[i]?.getD Rust.empty).sizes =
        ((stage (stageNumber role (1+i))).samples * 2^depth (stageNumber role (1+i)) % 2^64,
          (2^depth (stageNumber role (1+i))).log2) := by
  rw [Rust.Round.sizes,Prod.mk.injEq]
  rfl

theorem all :
    ((load a role rest api c u).size = HayateSwitch.Source.links role ∧
      ∀ i < (load a role rest api c u).limit, (load a role rest api c u).checkAt i) ↔
      u.extensions.val.map Rust.Round.sizes = lengths role := by
  simp only [one,Inputs.limit]
  change (u.extensions.val.length = HayateSwitch.Source.links role ∧
    ∀ i < min (HayateSwitch.Source.links role) u.extensions.val.length, _) ↔ _
  constructor
  · rintro ⟨len,every⟩
    refine List.ext_getElem (by rw [List.length_map,len,lengths,List.length_ofFn]) ?_
    intro i hi _
    rw [List.length_map] at hi
    simpa only [lengths,List.getElem_map,List.getElem_ofFn,List.getElem?_eq_getElem hi,
      Option.getD_some] using every i (by omega)
  intro eq
  have len := congrArg List.length eq
  rw [List.length_map,lengths,List.length_ofFn] at len
  refine ⟨len,?_⟩
  intro i hi
  have lt := (lt_min_iff.mp hi).2
  have here := congrArg (fun l => l[i]?) eq
  change (u.extensions.val.map Rust.Round.sizes)[i]? = (lengths role)[i]? at here
  have within : i < (lengths role).length := by rw [lengths,List.length_ofFn]; omega
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,
    List.getElem?_eq_getElem within,Option.some.injEq] at here
  rw [List.getElem?_eq_getElem lt,Option.getD_some]
  simpa only [lengths,List.getElem_ofFn] using here

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
