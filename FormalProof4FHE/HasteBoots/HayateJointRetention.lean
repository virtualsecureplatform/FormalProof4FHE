module
public import FormalProof4FHE.HasteBoots.HayateJointWindow
public import FormalProof4FHE.HasteBoots.HayateJointTranscript

@[expose] public section
/-! Only the first transmission needs the extra seed records. After
that the joint opening reuses ordinary recursive retention. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire HayateDesign PublicCoin
open NativeRootMessage (Digest)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

variable {Y : Type} [Fintype Y] {a : Setup} {i : Fin 6}
    {r : Route (plan (E := Ext) liveRoots a i)} {bound : ℕ}
    {parse : Parse} {b : Registry} {s : Finset Digest} {role : Bool}
    (f : Family Y a bound)

open Retained (FitsAll span)

theorem retained_inner (all : FitsAll r) (src : Source Y r) (u : Selected i bound)
    (prev : Metadata → List Frame) :
    Retained b s role prev (inner b f src u) (inner (b.cut s) f src u) (3+span r) := by
  rw [show 3+span r = 1+(1+(1+span r)) by omega]
  unfold inner
  refine Retained.draw _ _ le_rfl fun z => ?_
  refine Retained.send (Preserved.copy _ (fun _ _ => le_rfl)) fun ans => ?_
  refine Retained.failure _ ?_
  refine Retained.draw _ _ le_rfl fun mix => ?_
  exact Retained.route _ all _ _ _ _

structure Retains (parse : Parse) (b : Registry) (s : Finset Digest) (role : Bool)
    {p : Script Y} (c c' : Codec Metadata p) : Prop where
  cap : ∀ m t, (c.frames m t).length ≤ 64
  prior : ∀ m (a : p.Play) g i j t u, i < j → p.locate a g i = some t →
    p.locate a g j = some u → c.frames m t <+: c.frames m u
  same : ∀ m t, c.valid m t → Kept parse b s role (c.frames m t) →
    c'.valid m t ∧ c'.frames m t = c.frames m t

variable [NeZero bound]

theorem retained_selected (all : FitsAll r) (depth : FirstDepth i) (le : 4+(3+span r) ≤ 64)
    (src : Source Y r) :
    Retains parse b s role (selectedCode parse b f src) (selectedCode parse (b.cut s) f src) where
  cap m t := by
    change (_ ++ (inner b f src t.1).frames m t.2).length ≤ _
    rw [List.length_append]
    exact (Nat.add_le_add (le_refl 4) ((retained_inner (b := b) (s := s) (role := role)
      f all src t.1 (fun _ => [])).cap m t.2)).trans le
  prior m a g j k t u jk ht hu := by
    unfold selected at a g t u ht hu
    rw [Dialogue.locate] at ht hu
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hu
    exact append_before ((retained_inner (b := b) (s := s) (role := role)
      f all src a.1 (fun _ => [])).prior m _ _ _ _ _ _ jk hw hv) _
  same m t valid keep := by
    let e := headerCode parse b i bound
    obtain ⟨l,h,hc⟩ := valid.1
    have seed := keep.seeds ⟨129,List.ofFn (m.roots 0)⟩
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    obtain ⟨ok,read⟩ := h.restrict (t.1.1.isLt.trans_le f.cap) depth seed
    obtain ⟨next,eq⟩ := (retained_inner f all src t.1 (fun m => e.put m t.1)).same
      m t.2 valid.2 keep.recs
    exact ⟨⟨⟨l,ok,hc.trans read.symm⟩,next⟩,congrArg (e.put m t.1 ++ ·) eq⟩

theorem retained_branch (role : Bool) :
    Retains parse b s role (codec parse b f role) (codec parse (b.cut s) f role) := by
  have fits := Registry.fit liveRoots a
  cases role with
  | false =>
    exact retained_selected (r := switching liveRoots a) f ⟨fits 0,fits 1⟩
      (.inl rfl) (by change 21 ≤ 64; decide) f.key
  | true =>
    exact retained_selected (r := rotation liveRoots a) f ⟨fits 2,fits 3,fits 4,fits 5⟩
      (.inr rfl) (by change 49 ≤ 64; decide) f.main

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
