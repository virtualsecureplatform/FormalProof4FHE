module
public import FormalProof4FHE.HasteBoots.HayateRustLaunch

@[expose] public section
/-!
# Public transcript bootstrap

The source branch is selected by the descriptor's immutable version.
Keep the exact prefix of calls, profile argument and constructor frames.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustBootstrap
noncomputable section

open HayateRustLaunch HayateRustCalls HayateRustChain HayateRustFlow HayateRustRun HayateRustSource
open HayateRustEntry HayateRustDeferred

set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {k : Entry} {x y z : S}
    {bundle setup : Value α} {r : Local α} {t : List (Event (Call α))}

abbrev build := "helper::transcript::impl::new_classical_atomic_columns"
abbrev message := "helper::transcript::impl::append_message"

theorem chosen (tr : Record library m trustedParent.id a r t) (v : (a.arg 0).get 0 = .word 5) :
    Follows trustedParent.columnsPlan t := by
  apply trustedParent.columnsOrder
  refine accepts_narrow (tests := trustedParent.guards) ?_ tr.control
  intro g h enabled
  unfold trustedParent.columnsMode
  split
  next eq =>
    rw [eq] at enabled
    change g.admits ((a.arg 0).get 0).tag = true at enabled
    rw [v] at enabled
    exact enabled
  rfl

theorem constructor_calls (h : Run library m fx (.body trustedParent.id) a x y)
    (v : (a.arg 0).get 0 = .word 5) :
    ∃ u z t d p c b,
    d.arg 0 = a.arg 0 ∧ Run library m fx (.body profileHash.id) d x u ∧
    p.arg 0 = d.out.get 0 ∧ Run library m fx (.foreign build) p u z ∧
    c.arg 1 = .bytes [99,108,97,115,115,105,99,97,108,32,116,114,117,115,116,101,100,32,112,114,111,102,105,108,101] ∧
    c.arg 2 = a.arg 0 ∧ Run library m fx (.foreign message) c z t ∧
    Run library m fx (.foreign "mir::return") b t y := by
  obtain ⟨_,_,tr,seq⟩ := decompose h
  obtain ⟨u,⟨d,_,⟨ret,_,args⟩,hi⟩,tail⟩ := (seq _ (chosen tr v)).next
  obtain ⟨z,⟨p,_,⟨_,_,params⟩,hp⟩,rest⟩ := tail.next
  obtain ⟨t,⟨c,_,⟨_,_,msg⟩,hc⟩,done⟩ := rest.next
  obtain ⟨_,⟨b,_,_,hb⟩,fin⟩ := done.next
  rw [← fin.done]
  refine ⟨u,z,t,d,p,c,b,args.1,hi,?_,hp,msg.1,msg.2.1,hc,hb⟩
  exact params.1.trans (congrArg (fun v : Value α => v.get 0) ret)
def prior (fn : Target) :=
  fn = .foreign getter ∨ fn = .foreign "pcs::classical_profile::impl::validate_field" ∨
  fn = .body profileHash.id ∨ fn = .foreign "core::cmp::PartialEq::ne" ∨
  fn = .foreign "core::cmp::impls::impl::ne"

theorem prefix_calls {R : S → S → Prop}
    (h : BoundFront m fx k bundle setup x y)
    (join : ∀ {x y z}, R x y → R y z → R x z)
    (idle : ∀ {fn a x y}, prior fn → Run library m fx fn a x y → R x y) :
    ∃ u v z g c, R x u ∧ g.arg 0 = bundle ∧ Run library m fx (.foreign getter) g u v ∧
      c.arg 0 = g.out ∧ Run library m fx (.body trustedParent.id) c v z ∧
      ∃ a r t, Chain (AtFront m fx k a r t) (path [10,11]) z y := by
  obtain ⟨a,r,t,hb,_,chain⟩ := h
  obtain ⟨_,⟨_,_,_,h1⟩,more1⟩ := chain.next
  obtain ⟨_,⟨_,_,_,h2⟩,more2⟩ := more1.next
  obtain ⟨_,⟨_,_,_,h3⟩,more3⟩ := more2.next
  obtain ⟨_,⟨_,_,_,h4⟩,more4⟩ := more3.next
  obtain ⟨_,⟨_,_,_,h5⟩,more5⟩ := more4.next
  obtain ⟨_,⟨_,_,_,h6⟩,more6⟩ := more5.next
  obtain ⟨u,⟨_,_,_,h7⟩,more7⟩ := more6.next
  obtain ⟨v,⟨g,_,⟨ret,_,arg⟩,get⟩,more⟩ := more7.next
  obtain ⟨z,⟨c,_,⟨_,_,inp⟩,call⟩,tail⟩ := more.next
  have base : R x u := by
    refine join (idle ?_ h1) (join (idle ?_ h2) (join (idle ?_ h3) (join (idle ?_ h4)
      (join (idle ?_ h5) (join (idle ?_ h6) (idle ?_ h7))))))
    all_goals
      cases k <;> unfold prior
    all_goals
      first
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr (.inl rfl))
      | exact .inr (.inr (.inr (.inl rfl)))
      | exact .inr (.inr (.inr (.inr rfl)))
  cases k <;> exact ⟨u,v,z,g,c,base,arg.1.trans hb,get,inp.1.trans ret,call,a,r,t,tail⟩
end
end FormalProof4FHE.HasteBoots.HayateRustBootstrap
