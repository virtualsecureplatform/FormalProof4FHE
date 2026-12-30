module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameChecked
public import FormalProof4FHE.HasteBoots.HayateSwitchVecTotal

@[expose] public section
/-! Load arbitrary statement and proof vectors into the five Rust
arguments. Contents are parameters to the length proof. Stage dimensions
are read from the six projected code profiles. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}
open HayateDesign
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open Wire Wire.Replay
variable {H : Type}
variable (arg : Rust.Public) (pf : Rust.Proof)


structure Payload (X : Type) where
  extension : Sextic → Cell X
  digest : Digest → Cell X
  opening : Rust.Round → Cell X
  tag : Cell X
  prepared : Cell X
  plan : Fin 6 → Nat → Cell X

def ofList {Y : Type} (put : Y → Cell X) (xs : List Y) : Slice X :=
  ⟨xs.length,fun i => (xs[i]?.map put).getD .empty⟩

def links (role : Bool) : Nat := if role then 3 else 1

def stageNumber (role : Bool) (i : Nat) : Fin 6 :=
  let j := if role then 2+i else i
  ⟨j%6,Nat.mod_lt _ (by decide)⟩

variable (data : Payload X)

def loadStage (j : Fin 6) : Layer X :=
  ⟨(stage j).K,2^depth j,(stage j).samples,(stage j).draws,data.plan j⟩

def loadRound (r : Rust.Round) : Round X :=
  ⟨ofList data.extension r.answers.val,
    ofList (fun xy => Cell.vector 2 (fun i =>
      if i = 0 then data.extension xy.1 else data.extension xy.2)) r.polys.val,
    data.opening r⟩

def load : Args X where
  links := links arg.role
  stage i := loadStage data (stageNumber arg.role i)
  tag := data.tag
  root := data.digest arg.root
  weights := ofList data.extension arg.weights
  digest := data.prepared
  targets := ofList data.extension arg.targets
  roots := ofList data.digest pf.roots.val
  size := pf.rounds.val.length
  round i := loadRound data (pf.rounds.val[i]?.getD Rust.empty)
  last := ofList data.extension pf.table.val

theorem valid_rows : (load arg pf data).nonzero := by
  intro i _
  change 2^depth _ ≠ (0:Nat)
  exact pow_ne_zero _ (by decide)

def required (role : Bool) (i : Nat) :=
  let j := stageNumber role i
  ((2^depth j * (stage j).samples) % 2^64, if i = 0 then 0 else (2^depth j).log2)

def lengths (role : Bool) :=
  List.ofFn fun i : Fin (links role+1) => required role i.val

theorem length_table :
    lengths false = [(4,0),(48,3)] ∧ lengths true = [(48,0),(112,4),(112,4),(48,3)] := by
  decide +kernel

theorem good_length (i : Nat) :
    (load arg pf data).good i ↔
      (pf.rounds.val[i]?.getD Rust.empty).sizes = required arg.role i := by
  rw [Rust.Round.sizes,required,Prod.mk.injEq]
  rfl

theorem sizes :
    ((load arg pf data).size = (load arg pf data).links+1 ∧
      ∀ i, i < (load arg pf data).links+1 → (load arg pf data).good i) ↔
      pf.rounds.val.map Rust.Round.sizes = lengths arg.role := by
  simp only [good_length]
  change (pf.rounds.val.length = links arg.role+1 ∧ _) ↔ _
  constructor
  · rintro ⟨len,all⟩
    refine List.ext_getElem (by rw [List.length_map,len,lengths,List.length_ofFn]) ?_
    intro i hx hy
    rw [List.length_map] at hx
    simpa only [lengths,List.getElem_map,List.getElem_ofFn,List.getElem?_eq_getElem hx,
      Option.getD_some] using all i (len ▸ hx)
  intro eq
  have len := congrArg List.length eq
  rw [List.length_map,lengths,List.length_ofFn] at len
  refine ⟨len,?_⟩
  intro i h
  have lt : i < pf.rounds.val.length := len.symm ▸ h
  have here := congrArg (fun l => l[i]?) eq
  have inBounds : i < (lengths arg.role).length := by
    rw [lengths,List.length_ofFn]
    exact h
  change (pf.rounds.val.map Rust.Round.sizes)[i]? = (lengths arg.role)[i]? at here
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,
    List.getElem?_eq_getElem inBounds,Option.some.injEq] at here
  rw [List.getElem?_eq_getElem lt,Option.getD_some]
  simpa only [lengths,List.getElem_ofFn] using here

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
