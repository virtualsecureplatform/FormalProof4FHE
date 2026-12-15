module
public import FormalProof4FHE.HasteBoots.WhirHonestChain

@[expose] public section
/-! A single generated proof passes the entire auxiliary continuation.
The preceding root in each round is the root of the next opening. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReplay
open InputIndexedOracle NativeTranscript
open WhirHonestChain
open WhirOodBinding (Auxiliary)
open WhirHonestStage (Result ready)
open WhirGroundQueries (answer)
open WhirContinuation (program Trace)
open WhirProofLoop (Proof)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (w : World) (c : Setup)
    (ns : Nonces) (x : Result 2) (y z : Result 3) (r : WhirHonestExecute.Result 1)

def Bound := WhirHonestFirst.Bound aux w c.inst c.tab c.a c.m c.data c.beta

theorem replay (bound : Bound aux w c)
    (one : first aux w c ns.one = some x) (two : second aux w c x ns.two = some y)
    (three : third aux w c x y ns.three = some z) (endCheck : last aux w c x y z = some r)
    (valid : Valid aux w c x y z r ns.final) :
    answer (program aux c.fuel c.inst c.data c.beta c.eta c.pre
      (proof aux w c x y z r ns.final) c.tab) w = some ⟨x.out,y.out,z.out,r.2⟩ := by
  have hx := ready aux.first w 0 c.fuel (state0 c) (row0 c) c.pre
    (tree w c aux.second 1) ns.one x one
  have hy := ready aux.second w 1 c.fuel (state1 aux w c x) (row1 c x) x.out.reply.post
    (tree w c aux.third 2) ns.two y two
  have hz := ready aux.third w 2 c.fuel (state2 aux w c x y) (row2 c x y) y.out.reply.post
    (root3 aux w c) ns.three z three
  obtain ⟨px,cx⟩ := WhirHonestFirst.carry aux w c.inst c.tab c.a c.m c.data c.beta c.eta
    c.fuel c.pre x.stage x.out bound hx.checks hx.reply hx.ood
  obtain ⟨py,cy⟩ := WhirHonestShift.carry aux.second (state1 aux w c x) y.stage y.out
    (row1 c x) w 1 c.fuel x.out.reply.post c.inst.commitments.ctx (by decide) (by decide)
    (size1 aux w c x) cx hy.checks hy.reply hy.ood
  obtain ⟨pz,cz⟩ := WhirHonestShift.carry aux.third (state2 aux w c x y) z.stage z.out
    (row2 c x y) w 2 c.fuel y.out.reply.post c.inst.commitments.ctx (by decide) (by decide)
    (size2 aux w c x y) cy hz.checks hz.reply hz.ood
  refine WhirHonestTerminal.continuation aux c.inst c.data c.beta c.eta
    (proof aux w c x y z r ns.final) x.out y.out z.out (row3 c x y z) w c.fuel r ns.final
    c.pre c.tab px ?_ ?_ cz endCheck hz.next valid
  · simp only [proof,hx.next]
    exact py
  · simp only [proof,hy.next]
    exact pz

theorem generated (bound : Bound aux w c) (p : Proof) (tr : Trace)
    (h : build aux w c ns = some (p,tr)) :
    p.firstPath.paths.length = c.tab.keys.length ∧
    answer (program aux c.fuel c.inst c.data c.beta c.eta c.pre p c.tab) w = some tr := by
  simp only [build,Option.bind_eq_some_iff] at h
  obtain ⟨u,h1,v,h2,l,h3,recs,h4,h⟩ := h
  split at h
  next valid =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨WhirHonestBase.count w c.inst.commitments.ctx c.tab
      (WhirHonestSource.blocks aux.first.w c.a aux.first.half)
      (WhirHonestSource.mask aux.first.w c.m) u.out.reply.queries.unique,
      replay aux w c ns u v l recs bound h1 h2 h3 h4 valid⟩
  next => contradiction

end
end FormalProof4FHE.HasteBoots.WhirHonestReplay
