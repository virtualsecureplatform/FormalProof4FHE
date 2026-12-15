module
public import FormalProof4FHE.HasteBoots.WhirTopFraction

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTopCircuit
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirTopFraction (Placement Data Row registration patch)
open WhirLookupRegistration (Setup Draws slot_safe)
open WhirLookupLayout (slots count)
open WhirGateLayout (Circuit)
open WhirAuxBuilder (Patch Disjoint Holds install)
open WhirMultiplicity (Lookup circuit)
open WhirDeltaGroups (Separated)
open WhirGateCubic (Correct)
noncomputable section

structure Stage (s : Setup) (n m : ℕ) where
  top : Data s
  draws : Draws s
  delta : K
  loc : Placement s n m
  mult : Fin n
  follows : loc.eqBase + 3*slots s.keys ≤ mult.val

variable {br ks : Setup} {n m k : ℕ}

structure Design (br ks : Setup) (n m k : ℕ) where
  template : Circuit n m k
  left : Stage br n m
  right : Stage ks n m
  claims : WhirAuxWire.Pair
  gates : left.loc.gateBase + 5*slots br.keys ≤ right.loc.gateBase
  equations : left.mult.val < right.loc.eqBase

variable (d : Design br ks n m k)

def base : Lookup n m k :=
  ⟨d.template,registration br d.left.top d.left.draws d.left.delta,
    registration ks d.right.top d.right.draws d.right.delta,slot_safe br _ _ _,slot_safe ks _ _ _,
    d.left.mult,d.right.mult,by
      have h := d.equations
      have j := d.right.follows
      intro eq
      rw [eq] at h
      omega,d.claims⟩

abbrev Indices (br ks : Setup) (l : ℕ) := (Row br × Fin l) ⊕ (Row ks × Fin l)

def both : Patch (Indices br ks 5) (Indices br ks 3) n m :=
  let x := patch br d.left.top d.left.loc
  let y := patch ks d.right.top d.right.loc
  ⟨Sum.elim x.mul y.mul,Sum.elim x.pos y.pos,Sum.elim x.eqn y.eqn⟩

def spec := install (both d) (base d)

theorem separate {I J X : Type} {l : I → X} {r : J → X}
    (hl : Function.Injective l) (hr : Function.Injective r)
    (ne : ∀ i j, l i ≠ r j) : Function.Injective (Sum.elim l r) := by
  rintro (i|j) (i'|j') e
  · exact congrArg Sum.inl (hl e)
  · exact False.elim (ne i j' e)
  · exact False.elim (ne i' j e.symm)
  · exact congrArg Sum.inr (hr e)

theorem disjoint : Disjoint (both d) (base d) := by
  have lm := d.left.follows
  have rm := d.right.follows
  have order := d.equations
  have gates := d.gates
  have eqpos (i : Indices br ks 3) :
      ((both d).pos i).val ≠ d.left.mult.val ∧ ((both d).pos i).val ≠ d.right.mult.val := by
    rcases i with ⟨i,j⟩|⟨i,j⟩
    · change d.left.loc.eqBase + 3*i.val + j.val ≠ _ ∧ d.left.loc.eqBase + 3*i.val + j.val ≠ _
      have hi := i.isLt
      omega
    · change d.right.loc.eqBase + 3*i.val + j.val ≠ _ ∧ d.right.loc.eqBase + 3*i.val + j.val ≠ _
      have hi := i.isLt
      omega
  refine ⟨?_,?_,fun i e => (eqpos i).1 (congrArg Fin.val e),fun i e => (eqpos i).2 (congrArg Fin.val e)⟩
  · intro u v huv
    refine separate (WhirTopFraction.distinct_mul br d.left.top d.left.loc)
      (WhirTopFraction.distinct_mul ks d.right.top d.right.loc) ?ne (a₁ := u) (a₂ := v) ?_
    rotate_left
    · cases u <;> cases v <;> exact huv
    rintro ⟨i,j⟩ ⟨r,s⟩ h
    have eq : d.left.loc.gateBase + 5*i.val + j.val = d.right.loc.gateBase + 5*r.val + s.val :=
      congrArg Fin.val h
    have hi := i.isLt
    omega
  · refine separate (WhirTopFraction.distinct_eq br d.left.top d.left.loc)
      (WhirTopFraction.distinct_eq ks d.right.top d.right.loc) ?_
    rintro ⟨i,j⟩ ⟨r,s⟩ h
    have eq : d.left.loc.eqBase + 3*i.val + j.val = d.right.loc.eqBase + 3*r.val + s.val :=
      congrArg Fin.val h
    have hi := i.isLt
    omega


theorem fractions (a g b h : Memory)
    (ok : Correct (circuit (spec d)) a g)
    (zero : ∀ i, ((circuit (spec d)).equations i).value a g = 0)
    (hb : Separated (spec d).br 1 a b) (hk : Separated (spec d).ks 2 a h) :
    WhirTopFraction.Result a br d.left.top d.left.draws d.left.delta b ∧
    WhirTopFraction.Result a ks d.right.top d.right.draws d.right.delta h := by
  have rows := WhirAuxBuilder.holds a g _ _ (disjoint d) ok zero
  exact ⟨WhirTopFraction.result a g br d.left.top d.left.loc _ _ b 1
    ⟨fun i => rows.1 (.inl i),fun i => rows.2 (.inl i)⟩ hb,
    WhirTopFraction.result a g ks d.right.top d.right.loc _ _ h 2
    ⟨fun i => rows.1 (.inr i),fun i => rows.2 (.inr i)⟩ hk⟩

open WhirLookupRegistration (merges sum_reps)
open WhirPriorScalars (rate)
open WhirLookupGroups (extra)

theorem groups (s : Setup) : count s.keys ≤ slots s.keys := by
  have h := merges s.keys []
  rw [List.map_nil,List.sum_nil,zero_add,sum_reps,sum_reps] at h
  exact h

include d in
theorem combined_limit : count br.keys + count ks.keys ≤ 819 := by
  have small : 2^k ≤ 2^12 := Nat.pow_le_pow_right (by decide) (WhirGateLayout.rounds d.template.capacity)
  have cap := d.template.padded
  have bound := d.right.loc.gates
  have order := d.gates
  have hb := groups br
  have hk := groups ks
  omega

theorem combine_rate (q l r : ℕ) :
    rate q (2^33*l) + rate q (2^33*r) = rate q (2^33*(l+r)) := by
  unfold rate
  rw [Nat.mul_add,Nat.cast_add,← mul_add,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,add_mul]

include d in
theorem numeric {q : ℕ} (hq : q ≤ 2^128) :
    extra q (count br.keys) (count ks.keys) ≤ (q : ENNReal) * (1 / 2^174) := by
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  have single (u : ℕ) (cap : u ≤ 819) :
      rate q (2^33*u) ≤ (q : ENNReal) * (1 / (5*2^172)) := by
    unfold rate
    apply mul_le_mul_of_nonneg_left _ bot_le
    rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / (5*2^172) : ENNReal),
      ← mul_div_assoc,mul_one]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
    exact_mod_cast (Nat.mul_le_mul_right (5*2^172) (Nat.mul_le_mul_left (2^33) cap)).trans
      (show (2^33*819)*(5*2^172) ≤ WhirParameters.goldExt4Size by decide +kernel)
  have cache := WhirForkCache.numeric q hq
  rw [extra,combine_rate]
  refine (add_le_add (add_le_add cache cache) (single _ (combined_limit d))).trans ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_add]

open WhirMultiplicity (prepare publicData)
open WhirForkVerifier (Machine Result Wire Output pipeline stage inst)
open WhirGateLayout (terminal)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirLookupRegistration (Agrees Prelude before)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkExecution (Check)
open InputIndexedOracle (World law)

variable {index g : ℕ} (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (ctx : Digest) (design : WhirAuxFork.Parent → Design br ks n m k)
def registered (a : WhirAuxFork.Parent) := spec (design a)
variable [NeZero k] (q : ℕ) (after : WhirAuxFork.Parent → Wire k → Output k → Check Unit)
theorem machine (link : Agrees pr fuel attempts br ks mode (registered design))
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx (registered design)
        let program := pipeline pr pub (prepare (registered design) (before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered design a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (registered design a).br 1 (e.base 0) (e.base 1) ∧
          Separated (registered design a).ks 2 (e.base 0) (e.base 2) ∧
          WhirTopFraction.Result (e.base 0) br (design a).left.top (design a).left.draws
            (design a).left.delta (e.base 1) ∧
          WhirTopFraction.Result (e.base 0) ks (design a).right.top (design a).right.draws
            (design a).right.delta (e.base 2) := by
  obtain ⟨exc,size,good⟩ := WhirLookupRegistration.machine pr fuel attempts br ks mode ctx
    (registered design) q after link markers cfg hq
  refine ⟨exc,size.trans (add_le_add le_rfl (numeric (design WhirForkCache.fallback) hq)),?_⟩
  intro w out a p o pub prog st done old data i c aux P run
  obtain ⟨metadata,e,cross',term,zero,ok,l,r⟩ := good w out a p o done run
  exact ⟨metadata,e,cross',term,zero,ok,l,r,fractions (design a) _ _ _ _ ok zero l r⟩

end
end FormalProof4FHE.HasteBoots.WhirTopCircuit
