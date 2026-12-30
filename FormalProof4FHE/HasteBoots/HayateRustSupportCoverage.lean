module
public import FormalProof4FHE.HasteBoots.HayateRustSupportSites

@[expose] public section
/-!
# Bidirectional coverage of local helper invocations and callback paths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSupportCoverage

open HayateRustMir HayateRustSource HayateRustSource.Support HayateRustSupportSites
open HayateRustSupportGraph (inGraph reserved Walk imports)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k : Nat} {bb : Block} {fn : Callee} {names : List String} {r : Route} {d : Node}
def Suitable (r : Route) (names : List String) :=
  r.target < graph.length ∧ (∀ k ∈ r.callbacks, k < graph.length) ∧
    ∃ d, graph[r.target]? = some d ∧ (names = [] ∨ d.symbol ∈ names)

theorem suitable (h : accepts names r = true) : Suitable r names := by
  obtain ⟨ab,hit⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  have bound : r.target < graph.length := of_decide_eq_true a
  have eq := List.getElem?_eq_getElem bound
  refine ⟨bound,fun k f => of_decide_eq_true (List.all_eq_true.mp b k f),_,eq,?_⟩
  rw [eq] at hit
  rcases Bool.or_eq_true_iff.mp hit with ok|ok
  · exact .inl (List.isEmpty_iff.mp ok)
  · exact .inr (List.contains_iff_mem.mp ok)

theorem aligned {qs : List (Nat × List String)} {rs : List Route}
    (h : align qs rs = true) :
    (∀ b ns, (b,ns) ∈ qs → ∃ r ∈ rs, r.number = b ∧ Suitable r ns) ∧
    (∀ r ∈ rs, ∃ ns, (r.number,ns) ∈ qs ∧ Suitable r ns) := by
  induction qs generalizing rs with
  | nil => cases rs <;> simp_all [align]
  | cons x xs ih =>
    obtain ⟨b,ns⟩ := x
    cases rs with
    | nil => cases h
    | cons a tail =>
      simp only [align,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨rfl,ok⟩,rest⟩ := h
      obtain ⟨forward,back⟩ := ih rest
      constructor
      · intro i names member
        rcases List.mem_cons.mp member with eq|inside
        · cases eq
          exact ⟨a,List.mem_cons_self,rfl,suitable ok⟩
        · obtain ⟨r,hit,eq,t⟩ := forward i names inside
          exact ⟨r,.tail _ hit,eq,t⟩
      · intro r member
        rcases List.mem_cons.mp member with rfl|inside
        · exact ⟨ns,List.mem_cons_self,suitable ok⟩
        · obtain ⟨names,hit,t⟩ := back r inside
          exact ⟨names,.tail _ hit,t⟩
theorem method (top : i < count) :
    align ((methods i).blocks.filterMap (request i)) (roots i) = true :=
  List.all_eq_true.mp verified i (List.mem_range.mpr top)

theorem covered (top : i < count) (member : bb ∈ (methods i).blocks)
    (endOp : bb.endOp = .invoke j fn k) (localOp : required i fn = some names) :
    ∃ r ∈ roots i, r.number = bb.number ∧ Suitable r names := by
  refine (aligned (method top)).1 _ _ (List.mem_filterMap.mpr ⟨bb,member,?_⟩)
  simp only [request,endOp,localOp,Option.map_some]

theorem actual (top : i < count) (site : r ∈ roots i) :
    ∃ bb ∈ (methods i).blocks, bb.number = r.number ∧
      ∃ names, Suitable r names ∧
        ((∃ j fn k, bb.endOp = .invoke j fn k ∧ required i fn = some names) ∨
          (names = [] ∧ ∃ k, bb.endOp = .drop k)) := by
  obtain ⟨ns,entry,good⟩ := (aligned (method top)).2 _ site
  obtain ⟨block,mem,req⟩ := List.mem_filterMap.mp entry
  unfold request at req
  split at req
  · rename_i dst op next endOp
    cases choices : required i op with
    | none => rw [choices] at req; cases req
    | some names =>
      simp only [choices,Option.map_some,Option.some.injEq,Prod.mk.injEq] at req
      exact ⟨block,mem,req.1,ns,good,.inl ⟨dst,op,next,endOp,req.2 ▸ choices⟩⟩
  · rename_i k endOp
    simp only [Option.some.injEq,Prod.mk.injEq] at req
    exact ⟨block,mem,req.1,ns,good,.inr ⟨req.2.symm,k,endOp⟩⟩
  · cases req

/-- Start at either the immediate call or one of the higher-order
    operands, then travel any finite number of edges. -/
def Reaches (r : Route) (d : Node) :=
  ∃ x ∈ r.target :: r.callbacks, ∃ y, Walk x y ∧ graph[y]? = some d

theorem safe (top : i < count) (site : r ∈ roots i) (path : Reaches r d) :
    d.symbol ∉ reserved ∧ 0 < d.instances ∧
      (d.children = none → (d.symbol,d.instances) ∈ imports) := by
  obtain ⟨_,_,_,_,good,_⟩ := actual top site
  obtain ⟨x,start,y,walk,loc⟩ := path
  have bound : x < graph.length := by
    rcases List.mem_cons.mp start with rfl|other
    · exact good.1
    · exact good.2.1 _ other
  obtain ⟨e,found,properties⟩ := walk.declaration bound
  rw [loc] at found
  cases found
  exact properties
end
end FormalProof4FHE.HasteBoots.HayateRustSupportCoverage
