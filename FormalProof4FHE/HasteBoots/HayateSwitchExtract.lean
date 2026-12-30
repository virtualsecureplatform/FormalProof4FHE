module
public import FormalProof4FHE.HasteBoots.HayateSwitchBase

@[expose] public section
/-! An extractor that sees only the first oracle and the sampled replies. The error event includes either ambiguity or failure to output the claimed targets. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan Route HayateDesign NativeFields

variable {E : Type} [Field E] [Fintype E] {p : Plan E} {D : ℕ}

namespace Route

def onPoints (s : Route p) (y : p.Columns) (w : p.Message) (v : Bits p.d → E)
    (a : s.Opening) (z : p.Points) :=
  drawRows p.d fun γ =>
    s.run ((a z).2 γ) (p.afterFold z y (a z).1 w γ (combine γ v))

def checkEvent (s : Route p) (y : p.Columns) (w : p.Message) (v : Bits p.d → E)
    (a : s.Opening) (fail : p.Points → p.Replies → Prop) : Game :=
  .draw fun z : p.Points =>
    if fail z (a z).1 then s.onPoints y w v a z else .finish False

theorem event_bound {s : Route p} (legal : s.Legal D)
    (y : p.Columns) (w : p.Message) (v : Bits p.d → E)
    (a : s.Opening) (fail : p.Points → p.Replies → Prop)
    (covered : ∀ z r, Clean p.C p.A p.e z y →
      Supports p.C p.A p.e z y r (fun b => targets w b = v) → ¬fail z r) :
    Bounded D (s.cost+p.d+1) (s.checkEvent y w v a fail) := by
  have h := law legal
  refine .step _ (h.points y) ?_
  intro z hz
  have clean : Clean p.C p.A p.e z y := Classical.byContradiction fun bad =>
    hz (mem_filter.mpr ⟨mem_univ _,bad⟩)
  split
  · rename_i bad
    exact row_sound h.cap h.scalar clean (a z).1 w v (fun sup => covered z _ clean sup bad)
      _ (fun _ he => sound legal _ he)
  exact .reject id

end Route

variable [Algebra Goldilocks E] {g : Fin 6 → Goldilocks} {a : Setup} {i : Fin 6}

def chosen (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6)
    (y : BaseWord i) (z : Samples i E) (r : Table (Fin (stage i).samples) (depth i) E) :=
  (parents (baseCode g a i) (stage i).A y).filter fun b => read (idx i) z (embed E b) = r

def extract (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6)
    (y : BaseWord i) (z : Samples i E) (r : Table (Fin (stage i).samples) (depth i) E) :=
  if h : (chosen g a i y z r).Nonempty then some h.choose else none

omit [Fintype E] in
theorem chosen_mem {y : BaseWord i} {u : BaseTable i}
    {z : Samples i E} {r : Table (Fin (stage i).samples) (depth i) E}
    (mem : u ∈ parents (baseCode g a i) (stage i).A y)
    (eq : read (idx i) z (embed E u) = r) : u ∈ chosen g a i y z r :=
  mem_filter.mpr ⟨mem,eq⟩

theorem valid_embed {y : BaseWord i} {u : BaseTable i}
    {z : Samples i E} {r : Table (Fin (stage i).samples) (depth i) E}
    (mem : u ∈ chosen g a i y z r) :
    Valid (code g a i) (stage i).A (idx i) z (embed E y) r (embed E u) := by
  obtain ⟨mem,reply⟩ := mem_filter.mp mem
  have many := (mem_filter.mp mem).2
  refine ⟨parent_of_agreements _ many ?_,reply⟩
  intro j hj
  have agree := ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hj).2
  have he : bundle (code g a i) j (embed E u) = embed E (baseWord g a i u) j :=
    bundle_base u j
  rw [he]
  exact funext fun b => congrArg (algebraMap Goldilocks E) (congrFun agree b)

theorem singleton_chosen {y : BaseWord i}
    {z : Samples i E} {r : Table (Fin (stage i).samples) (depth i) E}
    (clean : Clean (code g a i) (stage i).A (idx i) z (embed E y)) {b : BaseTable i}
    (mem : b ∈ chosen g a i y z r) :
    chosen g a i y z r = {b} ∧ extract g a i y z r = some b := by
  have single (u) (h : u ∈ chosen g a i y z r) : u = b := by
    have same := unique clean (valid_embed h) (valid_embed mem)
    exact funext fun j => funext fun d =>
      (algebraMap Goldilocks E).injective (congrFun (congrFun same j) d)
  refine ⟨eq_singleton_iff_unique_mem.mpr ⟨mem,single⟩,?_⟩
  have ex : (chosen g a i y z r).Nonempty := ⟨b,mem⟩
  rw [extract,dite_eq_left ex,single _ ex.choose_spec]

def extractionFailure (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6)
    (y : BaseWord i) (w : Input i → E) (v : Bits (depth i) → E)
    (z : Samples i E) (r : Table (Fin (stage i).samples) (depth i) E) :=
  ¬∃ b, chosen g a i y z r = {b} ∧ extract g a i y z r = some b ∧ targets w (embed E b) = v

theorem extracts {s : Route (plan (E := E) g a i)}
    (basis : Basis (Fin 6) Goldilocks E) (unit : basis 0 = 1)
    (order : Fintype.card E = Profile.q) (ok : Good g a) (legal : s.Legal D)
    (y : BaseWord i) (w : Input i → E) (v : Bits (depth i) → E) (u : s.Opening) :
    Bounded D (s.cost + depth i + 1)
      (s.checkEvent (embed E y) w v u (extractionFailure g a i y w v)) := by
  refine event_bound legal _ _ _ _ _ ?_
  intro z r clean sup fail
  obtain ⟨c,⟨near,reply⟩,hw⟩ := sup
  let π : E →ₗ[Goldilocks] Goldilocks := (LinearMap.proj 0).comp basis.equivFun.toLinearMap
  have one : π 1 = 1 := by
    change basis.equivFun 1 0 = 1
    rw [← unit,basis.equivFun_self,ite_eq_left rfl]
  have size : (stage i).w < Fintype.card E := by
    rw [order]
    exact lt_of_le_of_lt (params i).2.2.2.1 (by decide +kernel)
  obtain ⟨b,eq,hb⟩ := descend π one (short g a i basis ok (depth i)) size y near
  subst c
  have chosenB : b ∈ chosen g a i y z r := chosen_mem hb reply
  have pick := singleton_chosen clean chosenB
  exact fail ⟨b,pick.1,pick.2,hw⟩


end
end FormalProof4FHE.HasteBoots.HayateSwitch
