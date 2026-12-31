module
public import FormalProof4FHE.HasteBoots.HayateJointLocal

@[expose] public section
/-! Detect any bad play by one low-density predicate. Its choice
can depend on all the other challenges and the bounded digest probe,
including the directory and all selected rows. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire HayateDesign PublicCoin
open NativeRootMessage (Digest)
open Wire.Replay (Coins Names SetupTail Ledger)
open HayateDatabase (Probe cache)
open WhirMultiProof (Cache Collision)
open HayateProbeFinding (Rule)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

namespace ReplayJoint

open Wire.Replay (blank rate_of_count)

variable {a : Setup} {b : Registry} {w : Proof a} {t : Addr a} {f : Coins} {i : ℕ}

def explains (parse : Parse) (rest : SetupTail) (d : Digest) (f : Coins)
    (c : Cache) (t : Addr a) :=
  ∃ free : ¬ Collision c, ∃ m,
    let r := labels parse (Registry.fromCache rest c free) a
    r.valid m t ∧ r.name m t = d ∧ (Program a).matchesPrefix (f ∘ r.name m) t

def read (parse : Parse) (a : Setup) (rest : SetupTail) (d : Digest) (f : Coins)
    (c : Cache) : Response → Prop :=
  if h : ∃ t : Addr a, explains parse rest d f c t then (Program a).bad 25 h.choose
  else fun _ => False

variable {parse : Parse}

theorem identified {rest : SetupTail} {d : Digest} {c : Cache}
    (h : explains parse rest d f c t) :
    read parse a rest d f c = (Program a).bad 25 t := by
  have yes : ∃ v : Addr a, explains parse rest d f c v := ⟨t,h⟩
  rw [read,dite_eq_left yes]
  obtain ⟨free,m,ok,tag,prior⟩ := h
  obtain ⟨_,u,ok',tag',prior'⟩ := yes.choose_spec
  have eq := (labels parse (Registry.fromCache rest c free) a).unique f u yes.choose m t
    ok' ok (tag'.trans tag.symm) prior' prior
  rw [eq]

theorem recovered (reg : valid parse b f w) (hi : i < 25) (loc : atIndex parse b f w i = some t) :
    let d := (labels parse b a).name w t
    read parse a b.rest d (blank f d) ((probe parse d).read b.cache) = (Program a).bad 25 t := by
  let d := (labels parse b a).name w t
  let s := (slice parse d).keys b.cache
  have ok := reg i hi t loc
  have keys := captures ok
  have loc' := cleared reg hi loc keys
  obtain ⟨hv,eq⟩ := retained ok keys
  apply identified
  exact ⟨restricted_free s b.unique,w,hv,eq,(Dialogue.located _ _ _ _ loc').2⟩

variable {V : Type}

def rule (parse : Parse) (a : Setup) (rest : SetupTail) (name : V → Digest) :
    Rule Digest Response V where
  name := name
  read f d := (probe parse d).map (read parse a rest d (blank f d))
  fixed f x y := by simp only [blank,Function.update_idem]

theorem cheap (parse : Parse) (a : Setup) (rest : SetupTail) (name : V → Digest) :
    (rule parse a rest name).cheap (1 / (2:ℝ)^266) := by
  intro f x old
  simp only [rule,Probe.map]
  apply rate_of_count
  unfold read
  split
  · rename_i h
    exact (Program a).small 25 h.choose
  · simp only [filter_false,card_empty,zero_mul,Nat.zero_le]

def charged (parse : Parse) (a : Setup) (b : Registry) (f : Coins) (names : Names) :=
  ∃ w : Proof a, (Program a).win w.2 (f ∘ (labels parse b a).name w) ∧ valid parse b f w ∧
    ∀ i : Fin 25, ∀ t, atIndex parse b f w i.val = some t → (labels parse b a).name w t = names i

theorem detects {names : Names} (hp : Dialogue.Protected 25 (Program a))
    (failure : charged parse a b f names) :
    ∃ i, read parse a b.rest (names i) (blank f (names i))
      ((probe parse (names i)).read b.cache) (f (names i)) := by
  obtain ⟨w,win,reg,link⟩ := failure
  obtain ⟨i,hi,t,loc,_,hit⟩ := (Program a).cover hp _ _ win
  refine ⟨⟨i,hi⟩,?_⟩
  rw [← link ⟨i,hi⟩ t loc,recovered reg hi loc]
  exact hit

end ReplayJoint

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
