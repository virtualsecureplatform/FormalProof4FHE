module
public import FormalProof4FHE.HasteBoots.HayateJointCombine

@[expose] public section
/-! The joint vector traversal consumes extension zero before
delegating to the ordinary extension loop. This accounts for the shift
between roots, polynomials, and openings at each stage. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay PublicCoin HayateDesign NativeFields
open WhirMultiProof (Raw baseValue)
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Rust (Vec Round elems takeN)
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 1024

namespace Vectors
variable {a : Setup} {i : Fin 6} {w : Fin 1024} {p q : Plan K}

open Verifier (P firstView)
open Rust (schedule terminal)
variable {tail : Route q} {l : Plan.Layout (P a i) q} {c : Claim w} {u : Authentication}
    (src : PublicCoin.Source Response (.step l tail))
    (enc : (Route.step l tail).Format Goldilocks) (api : Backend) (f : Feed)

theorem parts (ok : preflight i tail c u) :
    ∃ root rs x xs, u.roots.val = root::rs ∧ u.extensions.val = x::xs ∧
      rs.length = xs.length ∧ (x::xs).map Round.sizes = schedule tail false := by
  obtain ⟨_,_,_,len,_,shape⟩ := (preflight_iff _ _ _ _).mp ok
  cases h : u.extensions.val with
  | nil => rw [h] at shape; exact (Rust.present tail false shape.symm).elim
  | cons x xs =>
    rw [h] at shape len
    cases r : u.roots.val with
    | nil => simp [r] at len
    | cons root rs =>
      rw [r] at len
      exact ⟨_,_,_,_,rfl,rfl,Nat.succ.inj len,shape⟩

theorem aligned (tail : Route q) (i : Fin 6) (c : Claim w) {root : Digest} {rs : List Digest}
    (h : u.roots.val = root::rs) (H : Hash) :
    Rust.aligned ((packet i tail c u).style H) 1 root rs := by
  refine Rust.shift (root := H c.key) (i := 0) ⟨rfl,?_⟩
  intro j d hx
  rw [← h] at hx
  rw [Nat.add_comm]
  simp only [Verifier.Packet.style,packet,hx,Option.getD_some]

def transition (c : Claim w) (u : Authentication)
    (z : Samples i Ext) (mix : Scales (w.val+1) Ext) (s : Cursor) : Outcome :=
  match u.roots.val,u.extensions.val with
  | next::rs,x::xs =>
    let v := firstView a i (elems _ c.point) (elems _ c.targets) z (replies _ _ u.answers.val) mix
    let t := Cursor.feed api.hash s [⟨8,List.ofFn next⟩]
    sample api.hash f t [request 3 (q.m*q.t)] (first (s := tail) src.steps.2).points.read fun points t' =>
      let w := Cursor.feed api.hash t' [fieldFrame 6 (x.answers.val.map value)]
      sample api.hash f w [request 4 (P a i).count] src.steps.1.ids.read fun ids w' =>
        inspect (i := i) c u api mix ids w' fun y b =>
          sample api.hash f b (batchFrames (v.sparse y) ids) (src.steps.1.coeff ids).read fun β a =>
            let sum := v.batch y ids β
            let residual := enc.1.val.update v.residual (v.sparse y) ids β
            Rust.steps api f src.coin q.d x.polys.val a sum fun γ result =>
              Rust.loop api f src.coin u.finalTable.val tail enc.2 src.steps.2
                (sexticFmt q) next rs x xs
                ⟨points,x.response q,γ,result,residual.shrink enc.1.property.size enc.1.property.len γ⟩
  | _,_ => .reject

theorem transition_eq (ok : preflight i tail c u) (z : Samples i Ext)
    (mix : Scales (w.val+1) Ext) (s : Cursor) :
    transition src enc api f c u z mix s =
      (packet i tail c u).transition src enc api f z mix s := by
  obtain ⟨next,rs,x,xs,roots,ext,len,shape⟩ := parts ok
  have size := Rust.first_sizes shape
  have polys : x.polys.val.length = q.d := size.2
  have sync := aligned tail i c roots api.hash
  have endLen := ((preflight_iff _ _ _ _).mp ok).2.2.2.2.1
  have more (v : View q) := funext (fun b =>
    Rust.loop_eq api f src.coin u.finalTable.val _ tail enc.2 src.steps.2
      (sexticFmt q) _ _ _ _ _ v b false sync len shape endLen)
  have exam : inspect (i := i) (t := (P a i).count) c u api mix =
      (packet i tail c u).inspect api mix :=
    funext fun ids => funext fun b => funext fun k => inspect_eq (i := i) tail c u api mix ids b k
  simp only [transition,Verifier.Packet.transition,roots,ext,
    exam,Rust.step_eq api f src.coin (Rust.polynomial_order x polys),more,
    View.advanceView,Rust.Round.response]
  simp only [Verifier.Packet.style,packet,roots,ext,List.getElem?_cons_zero,
    Option.getD_some,List.headD_cons,List.tail_cons,Rust.Round.response,Rust.reply_order size.1]

end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
