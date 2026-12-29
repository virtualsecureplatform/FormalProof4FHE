module
public import FormalProof4FHE.HasteBoots.HayateRustQueries
public import FormalProof4FHE.HasteBoots.HayateRustChain

@[expose] public section
/-!
# The zero-grinding and single-OOD WHIR branches

These are release-path theorems. A nonzero nonce and any extra OOD
evaluations are impossible on a successful return with the public
switches off. We also constrain the order of the observable calls.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustOrdinary

open HayateRustFlow HayateRustCalls HayateRustSource HayateRustEntry HayateRustOpening
open HayateRustRounds HayateRustChain HayateRustRun HayateRustQueries

set_option maxHeartbeats 2700000
set_option maxRecDepth 26000

variable {α : Type} {m : Model α} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool}

def powGuard (bad : Bool) (g : Guard) : Bool :=
  match g.expr with
  | .arg 1 => g.admits 0
  | .unequal (.arg 2) (.size 0) => !bad || g.admits 1
  | _ => true

theorem noGrinding (off : a.arg 1 = .word 0)
    (h : Record library m proofOfWork.id a r t) :
    (a.arg 2).num = 0 ∧ ∀ e ∈ t, e.letter = 8 := by
  have path (bad : Bool) (hn : bad = true → (a.arg 2).num ≠ 0) :
      Accepts (narrow proofOfWork.code proofOfWork.guards (powGuard bad)) t := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g _ hit
    unfold powGuard
    split
    next eq => simpa only [eq,eval,off,Value.tag] using hit
    next eq =>
      cases bad
      · rfl
      · rw [eq] at hit
        change g.admits ((a.arg 2).num != 0).toNat = true at hit
        rw [bne_iff_ne.mpr (hn rfl)] at hit
        exact hit
    · rfl
  have only : confines (narrow proofOfWork.code proofOfWork.guards (powGuard false))
      (· == 8) proofOfWork.allowed = true := by decide +kernel
  have one (e) (he : e ∈ t) := beq_iff_eq.mp (confined only (path false (by simp)) e he)
  refine ⟨?_,one⟩
  apply Classical.byContradiction
  intro ne
  have test : forces (narrow proofOfWork.code proofOfWork.guards (powGuard true))
      0 proofOfWork.rejected = true := by decide +kernel
  obtain ⟨e,he,zero⟩ := forced test (path true fun _ => ne)
  rw [one _ he] at zero
  contradiction

def single (bad : Bool) (g : Guard) : Bool :=
  match g.expr with
  | .ge (.field 3 (.arg 1)) (.size 2) => g.admits 0
  | .unequal (.length (.field 2 (.field 1 (.arg 1))))
      (.saturated (.field 3 (.arg 1)) (.size 1)) => !bad || g.admits 1
  | _ => true

def alternate (b : Bool) : Nat := if b then 12 else 11

def singleOnly (b : Bool) (l : Nat) := l != 0 && l != 2 && l != alternate b

theorem oneOOD (off : (a.arg 1).get 3 = .word 0)
    (h : Record library m (stepId b) a r t) :
    (((a.arg 1).get 1).get 2).len = 0 ∧ ∀ e ∈ t, singleOnly b e.letter = true := by
  have path (bad : Bool) (hn : bad = true → (((a.arg 1).get 1).get 2).len ≠ 0) :
      Accepts (narrow (library (stepId b)).code (library (stepId b)).guards (single bad)) t := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g _ hit
    unfold single
    split
    next eq => simpa [eq,eval,off,Value.num,Value.tag] using hit
    next eq =>
      cases bad
      · rfl
      · simp only [eq,eval,off] at hit
        change g.admits ((((a.arg 1).get 1).get 2).len != 0).toNat = true at hit
        rw [bne_iff_ne.mpr (hn rfl)] at hit
        exact hit
    · rfl
  let mask := if b then liftStep.allowed else plainStep.allowed
  have only : confines (narrow (library (stepId b)).code (library (stepId b)).guards (single false))
      (singleOnly b) mask = true := by unfold mask; cases b <;> decide +kernel
  have one := confined only (path false (by simp))
  refine ⟨?_,one⟩
  apply Classical.byContradiction
  intro ne
  let tbl := if b then liftStep.rejected else plainStep.rejected
  have test : forces (narrow (library (stepId b)).code (library (stepId b)).guards (single true))
      0 tbl = true := by unfold tbl; cases b <;> decide +kernel
  obtain ⟨e,he,zero⟩ := forced test (path true fun _ => ne)
  have bad := one e he
  simp [singleOnly,zero] at bad

variable {S : Type} {fx : Effects α S} {x y : S}

theorem full {δ : Type} {body : Body} {trace : List (Event δ)}
    (h : Accepts (body.active m a r) trace) : Accepts body.code trace :=
  accepts_widen (g := body.active m a r) (fun _ h => (List.mem_filter.mp h).1) h

def Returned (fx : Effects α S) (x y : S) :=
  ∃ c, fx.leaf "mir::return" c x y

theorem leaf {n : String} (run : Run library m fx (.foreign n) a x y) :
    fx.leaf n a x y := by cases run with | foreign _ h => exact h

theorem idle (off : a.arg 1 = .word 0)
    (run : Run library m fx (.body proofOfWork.id) a x y) :
    (a.arg 2).num = 0 ∧ Returned fx x y := by
  obtain ⟨_,_,h,order⟩ := decompose run
  obtain ⟨nonce,only⟩ := noGrinding off h
  have ch := order proofOfWork.plan h.order
  obtain ⟨s,t,loop,⟨c,_,_,endCall⟩,tail⟩ := ch.until
  have eq := loop.absent (by
    intro l hl _ _
    apply no_child
    intro e he
    rw [only e he]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    omega)
  rw [eq,←tail.done]
  exact ⟨nonce,c,leaf endCall⟩

def Coin (fx : Effects α S) (label value : Value α) (x y : S) :=
  ∃ z c, c.arg 1 = label ∧ c.out = value ∧
    fx.leaf challenge c x z ∧ Returned fx z y

theorem coin (run : Run library m fx (.body extensionCoin.id) a x y) :
    Coin fx (a.arg 1) a.out x y := by
  obtain ⟨_,_,h,order⟩ := decompose run
  have ch := order _ (extensionCoin.order (full h.control))
  obtain ⟨z,⟨d,_,⟨out,_,arg⟩,draw⟩,tail⟩ := ch.next
  obtain ⟨u,⟨v,_,⟨_,_,res⟩,ret⟩,done⟩ := tail.next
  rw [← done.done]
  exact ⟨z,d,arg.1,Eq.trans (Eq.symm out) (Eq.symm res.1),leaf draw,v,leaf ret⟩

def label (s : String) : Value α := .bytes (s.toUTF8.data.toList.map fun v => v.toNat % 256)

def Post (fx : Effects α S) (key : String) (value : Value α) (x y : S) :=
  ∃ c, c.arg 1 = label key ∧ c.arg 2 = value ∧
    fx.leaf "helper::transcript::impl::append_message" c x y

def Fetch (fx : Effects α S) (d : Call α) (x y : S) :=
  ∃ t, fx.leaf "helper::transcript::impl::get_challenge_bytes" d x t ∧ Returned fx t y

theorem sample (run : Run library m fx (.body indices.id) a x y) :
    ∃ d, d.arg 1 = label "WHIR coset queries v1" ∧ Fetch fx d x y ∧
      ∃ es, fx.region (library indices.id) a x y es ∧ ∀ e ∈ es,
        Target.method library ((library indices.id).sites e.letter).target =
          "helper::transcript::impl::get_challenge_bytes" → e.data.call = d := by
  cases run with
  | @frame i a x y r es _ region ctrl seq args sub =>
    have flow := indices.order (full ctrl)
    have pair : ∃ d e, es = [⟨1,true,d⟩,⟨2,true,e⟩] := by
      cases flow with
      | repeatCall _ h => cases h
      | advance d h rest =>
        cases rest with
        | repeatCall _ h => cases h
        | advance e h' done =>
          cases done
          exact ⟨d,e,by rw [List.mem_singleton.mp h,List.mem_singleton.mp h']⟩
    obtain ⟨d,e,rfl⟩ := pair
    have D := args _ List.mem_cons_self rfl
    have rd := sub _ List.mem_cons_self rfl
    have re := sub _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    refine ⟨d.call,D.2.2.1,?_,_,region,?_⟩
    · cases seq with | cons _ _ _ tail =>
      cases tail with | cons _ _ _ last =>
        cases last
        exact ⟨_,leaf rd,_,leaf re⟩
    intro v hv eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · rfl
    · exact False.elim ((by decide +kernel :
        "mir::return" ≠ "helper::transcript::impl::get_challenge_bytes") eq)


def emitRoot (b : Bool) : Nat := if b then 10 else 9
def emitEval (b : Bool) : Nat := if b then 11 else 10
def sumSite (b : Bool) := if b then 9 else 8
def replySite (b : Bool) := if b then 18 else 14
def shiftSite (b : Bool) := if b then 19 else 15
def nextSite (b : Bool) := if b then 20 else 16
def quit (b : Bool) := if b then 21 else 17
def more (b : Bool) := if b then [7,8,13,14,15,16,17] else [7,12,13]

def tableSite (b : Bool) : Nat := if b then 13 else 12
def clear (a : Call α) : Bool := (((a.arg 1).get 6).get 1).tag != 1

theorem per_first (r : Local α) (first : ((a.arg 1).get 0).tag = 1) (unmasked : clear a = true)
    (g : Guard) (ok : g.admits (eval m a r g.expr).tag = true) :
    plainStep.ordinary g = true := by
  unfold plainStep.ordinary
  split
  next eq => rw [eq] at ok; rw [← first]; exact ok
  next eq =>
    rw [eq] at ok
    exact guard_not_one g (bne_iff_ne.mp unmasked) ok
  · rfl

def after (b : Bool) (a : Call α) : Plan :=
  if ((a.arg 1).get 0).tag = 1 then
    if clear a then [⟨[],[tableSite b]⟩,⟨[],[replySite b]⟩,⟨[],[shiftSite b]⟩,⟨[],[sumSite b]⟩,⟨[],[nextSite b]⟩,⟨[],[quit b]⟩]
    else [⟨more b,[replySite b]⟩,⟨[],[shiftSite b]⟩,⟨[],[sumSite b]⟩,⟨[],[nextSite b]⟩,⟨[],[quit b]⟩]
  else [⟨[],[7]⟩,⟨[],[replySite b]⟩,⟨[],[shiftSite b]⟩,⟨[],[sumSite b]⟩,⟨[],[nextSite b]⟩,⟨[],[quit b]⟩]

def middle (b : Bool) (a : Call α) : Plan :=
  [⟨[],[emitRoot b]⟩,⟨[],[1]⟩,⟨[2],[emitEval b,alternate b]⟩,⟨[],[3]⟩,
    ⟨[],[4]⟩,⟨[],[5]⟩,⟨[],[6]⟩] ++ after b a

theorem ordered (h : Record library m (stepId b) a r t) : Follows (middle b a) t := by
  unfold middle after
  split
  next first =>
    split
    next unmasked =>
      cases b
      · exact plainStep.firstOrder (accepts_narrow
          (f := fun g => g.admits (eval m a r g.expr).tag)
          (fun g _ x => per_first r first unmasked g x) h.control)
      · exact liftStep.firstOrder (accepts_narrow
          (f := fun g => g.admits (eval m a r g.expr).tag)
          (fun g _ x => per_first r first unmasked g x) h.control)
    · cases b
      · exact plainStep.order (full h.control)
      · exact liftStep.order (full h.control)
  next ne =>
    cases b
    · exact plainStep.laterOrder (accepts_narrow
        (f := fun g => g.admits (eval m a r g.expr).tag)
        (fun g _ x => per_step r ne g x) h.control)
    · exact liftStep.laterOrder (accepts_narrow
        (f := fun g => g.admits (eval m a r g.expr).tag)
        (fun g _ x => per_step r ne g x) h.control)

def Ranked (m : Model α) (fx : Effects α S) (input output : Value α) (x y : S) :=
  ∃ d, d.arg 0 = input ∧ d.out = output ∧ Run library m fx (.foreign rankMethod) d x y

def Sample (m : Model α) (fx : Effects α S) (u : HayateRustQueries.Input α)
    (output : Value α) (x y : S) :=
  ∃ d, Request u d ∧ d.out = output ∧ Run library m fx (.body indices.id) d x y

def Front (m : Model α) (fx : Effects α S) (a : Call α) (r : Local α) (x y : S) :=
  let args := a.arg 1
  let rp := args.get 1
  (rp.get 2).len = 0 ∧ (rp.get 6).num = 0 ∧
  ∃ t u v w s z,
    Post fx "WHIR round root v1" (.fields [args.get 0,rp.get 0]) x t ∧
    Coin fx (label "WHIR ood point v1") (r 1) t u ∧
    Post fx "WHIR ood eval v1" (.fields [args.get 0,rp.get 1]) u v ∧
    Returned fx v w ∧ Sample m fx (fromStep a) (r 4) w s ∧
    Coin fx (label "WHIR shift gamma v1") (r 5) s z ∧ Ranked m fx (r 4) (r 6) z y

def Extension (m : Model α) (fx : Effects α S) (u : HayateRustQueries.Input α)
    (indices : Value α) (x y : S) :=
  ∃ c, Check u indices c ∧ Run library m fx (.body extensionPath.id) c x y

theorem step_extension (h : Child library m fx (stepId b) a r t 7 x y) :
    Extension m fx (fromStep a) ((r 6).get 0) x y := by
  obtain ⟨c,_,⟨_,_,d⟩,run⟩ := h
  cases b <;> exact ⟨c,⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2.1⟩,run⟩

def Closing (m : Model α) (fx : Effects α S) (u : HayateRustQueries.Input α)
    (indices result : Value α) (x y : S) :=
  ∃ c, Check u indices c ∧ result = c.out ∧ Run library m fx (.body extensionPath.id) c x y

theorem end_extension (h : Child library m fx (whir b) a r t 7 x y) :
    Closing m fx (fromFinal b a r) ((r 6).get 0) (r 7) x y := by
  obtain ⟨c,_,⟨out,_,d⟩,run⟩ := h
  cases b <;> exact ⟨c,⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2.1⟩,out,run⟩

def Tables (m : Model α) (fx : Effects α S) (tables : Value α)
    (u : HayateRustQueries.Input α) (indices : Value α) (x y : S) :=
  ∃ c, c.arg 0 = tables ∧ c.arg 1 = indices ∧ c.arg 2 = .word u.height ∧
    c.arg 3 = .word (shift u.factor) ∧ Run library m fx (.body tablePaths.id) c x y

theorem table_check (h : Child library m fx (stepId b) a r t (tableSite b) x y) :
    Tables m fx (((a.arg 1).get 6).get 0) (fromStep a) ((r 6).get 0) x y := by
  obtain ⟨c,_,⟨_,_,d⟩,run⟩ := h
  cases b <;> exact ⟨c,d.1,d.2.1,d.2.2.1,d.2.2.2.1,run⟩

def Updates (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α) (r : Local α)
    (t : List (Event (Call α))) (x y : S) :=
  let R := Child library m fx (stepId b) a r t
  ∃ d u v w, R (replySite b) x d ∧ R (shiftSite b) d u ∧ R (sumSite b) u v ∧ R (nextSite b) v w ∧
    a.out = r (nextSite b) ∧ Returned fx w y

theorem finish_updates {s : S} (start : Child library m fx (stepId b) a r t (replySite b) x s)
    (h : Chain (Child library m fx (stepId b) a r t)
      [⟨[],[shiftSite b]⟩,⟨[],[sumSite b]⟩,⟨[],[nextSite b]⟩,⟨[],[quit b]⟩] s y) :
    Updates m fx b a r t x y := by
  obtain ⟨d,shift,h⟩ := h.next
  obtain ⟨u,sc,h⟩ := h.next
  obtain ⟨v,next,h⟩ := h.next
  obtain ⟨z,⟨c,_,⟨_,_,out⟩,ret⟩,tail⟩ := h.next
  rw [← tail.done]
  refine ⟨s,d,u,v,start,shift,sc,next,?_,?_⟩
  · cases b <;> exact out.1
  · cases b <;> exact ⟨c,leaf ret⟩

def Tail (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α) (r : Local α)
    (t : List (Event (Call α))) (x y : S) :=
  let R := Child library m fx (stepId b) a r t
  ∃ v, (if ((a.arg 1).get 0).tag = 1 then
      if clear a then Tables m fx (((a.arg 1).get 6).get 0) (fromStep a) ((r 6).get 0) x v
      else Many R (more b) x v
    else Extension m fx (fromStep a) ((r 6).get 0) x v) ∧
    Updates m fx b a r t v y

theorem finish_step
    (h : Chain (Child library m fx (stepId b) a r t) (after b a) x y) :
    Tail m fx b a r t x y := by
  unfold after at h
  by_cases first : ((a.arg 1).get 0).tag = 1
  · rw [ite_eq_left first] at h
    by_cases unmasked : clear a = true
    · rw [ite_eq_left unmasked] at h
      obtain ⟨v,paths,ch⟩ := h.next
      obtain ⟨_,shift,ch⟩ := ch.next
      exact ⟨v,by rw [ite_eq_left first,ite_eq_left unmasked]; exact table_check paths,
        finish_updates shift ch⟩
    rw [ite_eq_right unmasked] at h
    obtain ⟨v,_,loop,shift,ch⟩ := h.until
    exact ⟨v,by rw [ite_eq_left first,ite_eq_right unmasked]; exact loop,finish_updates shift ch⟩
  · rw [ite_eq_right first] at h
    obtain ⟨v,path,ch⟩ := h.next
    obtain ⟨_,shift,ch⟩ := ch.next
    exact ⟨v,by rw [ite_eq_right first]; exact step_extension path,finish_updates shift ch⟩

theorem round (off : (a.arg 1).get 3 = .word 0) (pow : ((a.arg 1).get 5).get 7 = .word 0)
    (run : Run library m fx (.body (stepId b)) a x y) :
    ∃ r t z, Record library m (stepId b) a r t ∧ Front m fx a r x z ∧ Tail m fx b a r t z y := by
  obtain ⟨r,t,h,order⟩ := decompose run
  obtain ⟨empty,only⟩ := oneOOD off h
  have ch := order _ (ordered h)
  obtain ⟨s1,⟨c1,_,⟨_,_,root⟩,out1⟩,ch⟩ := ch.next
  obtain ⟨s2,⟨c2,_,⟨r1,_,ood⟩,out2⟩,ch⟩ := ch.next
  obtain ⟨s3,⟨c3,_,⟨_,_,ev⟩,out3⟩,ch⟩ := ch.only (by
    intro i hi _ _
    apply no_child
    intro e he eq
    have good := only _ he
    rw [eq] at good
    simp only [singleOnly,Bool.and_eq_true,bne_iff_ne] at good
    simp at hi
    exact hi.elim good.2 good.1.2)
  obtain ⟨s4,⟨c4,_,⟨_,_,nonce⟩,out4⟩,ch⟩ := ch.next
  obtain ⟨s5,⟨q,_,⟨r4,_,req⟩,out5⟩,ch⟩ := ch.next
  obtain ⟨s6,⟨c6,_,⟨r5,_,gamma⟩,out6⟩,ch⟩ := ch.next
  obtain ⟨s7,⟨c7,_,⟨r6,_,rank⟩,out7⟩,ch⟩ := ch.next
  have hw : c4.arg 1 = .word 0 := by cases b <;> exact nonce.1.trans pow
  have hp : c4.arg 2 = ((a.arg 1).get 1).get 6 := by cases b <;> exact nonce.2.1
  obtain ⟨zero,idle⟩ := idle hw (by cases b <;> exact out4 : Run library m fx
    (.body proofOfWork.id) c4 s3 s4)
  rw [hp] at zero
  refine ⟨r,t,s7,h,⟨empty,zero,s1,s2,s3,s4,s5,s6,?_,?_,?_,idle,?_,?_,?_⟩,finish_step ch⟩
  · cases b <;> exact ⟨_,root.1,root.2.1,leaf out1⟩
  · have d : c2.arg 1 = label "WHIR ood point v1" := by cases b <;> exact ood.1
    have v : r 1 = c2.out := by cases b <;> exact r1
    rw [← d,v]
    apply coin (m := m)
    cases b <;> exact out2
  · cases b <;> exact ⟨_,ev.1,ev.2.1,leaf out3⟩
  · cases b <;> exact ⟨q,⟨req.1,req.2.1⟩,Eq.symm r4,out5⟩
  · have d : c6.arg 1 = label "WHIR shift gamma v1" := by cases b <;> exact gamma.1
    have v : r 5 = c6.out := by cases b <;> exact r5
    rw [← d,v]
    apply coin (m := m)
    cases b <;> exact out6
  · cases b <;> exact ⟨_,rank.1,Eq.symm r6,out7⟩

def invalidMask (b : Bool) (g : Guard) : Bool :=
  if b then
    match g.expr with
    | .unequal (.field 4 (.arg 0)) (.size 0) => g.admits 0
    | .field 13 (.arg 4) => g.admits 1
    | _ => true
  else
    match g.expr with
    | .arg 5 => g.admits 0
    | .field 3 (.arg 4) => g.admits 1
    | _ => true

theorem unmasked (plain : PlainArgs b a)
    (tail : b = true → (a.arg 0).get 4 = .word 0)
    (h : Record library m (whir b) a r t) :
    ((a.arg 4).get (maskSlot b)).tag ≠ 1 := by
  intro bad
  have path : Accepts (narrow (library (whir b)).code (library (whir b)).guards
      (invalidMask b)) t := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g _ hit
    cases b
    · simp only [invalidMask,Bool.false_eq_true,ite_false]
      split
      next eq => simp only [eq,eval,plain.2 rfl,Value.tag] at hit; exact hit
      next eq =>
        rw [eq] at hit
        rw [← bad]; exact hit
      · rfl
    · simp only [invalidMask,ite_true]
      split
      next eq => simp only [eq,eval,tail rfl,Value.num,Value.tag] at hit; exact hit
      next eq =>
        rw [eq] at hit
        rw [← bad]; exact hit
      · rfl
  let tbl := if b then liftChecks.masked else plainChecks.masked
  have test : forces (narrow (library (whir b)).code (library (whir b)).guards
      (invalidMask b)) 0 tbl = true := by unfold tbl; cases b <;> decide +kernel
  obtain ⟨e,he,zero⟩ := forced test path
  let mask := if b then liftChecks.reachable else plainChecks.reachable
  have only : confines (library (whir b)).code (· != 0) mask = true := by
    unfold mask; cases b <;> decide +kernel
  exact bne_iff_ne.mp (confined only (full h.control) e he) zero


def initialPlan (b : Bool) : Plan :=
  if b then liftChecks.startPlan else plainChecks.startPlan

def polyLabel (b : Bool) : Nat := if b then 28 else 15
def polySlot (b : Bool) : Nat := if b then 10 else 8
def nonceSlot (b : Bool) : Nat := if b then 12 else 10
def doneLabel (b : Bool) : Nat := if b then 9 else 8


def cosetSite (b : Bool) : Nat := if b then 37 else 20
def cubeSite (b : Bool) : Nat := if b then 38 else 21
def totalSite (b : Bool) : Nat := if b then 39 else 22

def endingPlan (b : Bool) : Plan :=
  [⟨[],[3]⟩,⟨[],[polyLabel b]⟩,⟨[],[4]⟩,⟨[],[5]⟩,⟨[],[6]⟩,⟨[],[7]⟩,
    ⟨[],[cosetSite b]⟩,⟨[],[cubeSite b]⟩,⟨[],[totalSite b]⟩,⟨[],[doneLabel b]⟩]

theorem terminal (ne : ((base b (a.arg 0)).get 2).len ≠ 1)
    (plain : PlainArgs b a) (tail : b = true → (a.arg 0).get 4 = .word 0)
    (beep : (base b (a.arg 0)).get 8 = .word 0)
    (h : Record library m (whir b) a r t) :
    Follows (initialPlan b ++ endingPlan b) t := by
  have noMask := unmasked plain tail h
  cases b
  · apply plainChecks.chronological
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g _ ok
    unfold plainChecks.regular
    split
    next eq => rw [eq] at ok; exact guard_not_one g ne ok
    next eq => rw [eq,eval,plain.2 rfl] at ok; exact ok
    next eq =>
      have arg : a.arg 6 = .variant 0 [] := plain.1
      rw [eq,eval,arg] at ok
      exact ok
    · rfl
  · apply liftChecks.chronological
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g _ ok
    have off : ((a.arg 0).get 3).get 8 = .word 0 := beep
    unfold liftChecks.regular
    split
    next eq => rw [eq] at ok; exact guard_not_one g ne ok
    next eq => rw [eq] at ok; exact guard_not_one g noMask ok
    next eq =>
      have arg : a.arg 5 = .variant 0 [] := plain.1
      rw [eq,eval,arg] at ok
      exact ok
    next eq => simp only [eq,eval,tail rfl] at ok; exact ok
    next eq => simp only [eq,eval,off] at ok; exact ok
    next eq => simp only [eq,eval,off] at ok; exact ok
    next eq => simp only [eq,eval,off] at ok; exact ok
    · rfl

def End (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α) (r : Local α) (x y : S) :=
  ((a.arg 4).get (nonceSlot b)).num = 0 ∧ ∃ t u v,
    Post fx "WHIR final poly v1" ((a.arg 4).get (polySlot b)) x t ∧ Returned fx t u ∧
    Sample m fx (fromFinal b a r) (r 5) u v ∧ Ranked m fx (r 5) (r 6) v y

def visitor (b : Bool) := ((library (whir b)).sites 3).target

theorem visitor_name : (visitor b).method library = visit b := by cases b <;> rfl

def FinalChecks (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α) (r : Local α)
    (t : List (Event (Call α))) (x y : S) :=
  let R := Child library m fx (whir b) a r t
  ∃ u v z, R (cosetSite b) x u ∧ R (cubeSite b) u v ∧ R (totalSite b) v z ∧ Returned fx z y

def Phases (m : Model α) (fx : Effects α S) (b : Bool) (a : Call α) (r : Local α)
    (t : List (Event (Call α))) (x y : S) :=
  let R := Child library m fx (whir b) a r t
  ∃ u v w z d, Chain R (initialPlan b) x u ∧
    (⟨3,true,d⟩ : Event (Call α)) ∈ t ∧ Visit b a r d ∧ Run library m fx (visitor b) d u v ∧
    End m fx b a r v w ∧ Closing m fx (fromFinal b a r) ((r 6).get 0) (r 7) w z ∧ FinalChecks m fx b a r t z y ∧ a.out = r (if b then 19 else 12)

theorem final_round (ne : ((base b (a.arg 0)).get 2).len ≠ 1)
    (pow : (base b (a.arg 0)).get 7 = .word 0)
    (plain : PlainArgs b a) (tail : b = true → (a.arg 0).get 4 = .word 0)
    (beep : (base b (a.arg 0)).get 8 = .word 0)
    (run : Run library m fx (.body (whir b)) a x y) :
    ∃ r t, Record library m (whir b) a r t ∧ Phases m fx b a r t x y := by
  obtain ⟨r,t,h,order⟩ := decompose run
  obtain ⟨u,left,ch⟩ := (order _ (terminal ne plain tail beep h)).split
  obtain ⟨v,⟨d,hd,⟨r3,_,args⟩,child⟩,ch⟩ := ch.next
  obtain ⟨s1,⟨c1,_,⟨_,_,poly⟩,out1⟩,ch⟩ := ch.next
  obtain ⟨s2,⟨c2,_,⟨_,_,nonce⟩,out2⟩,ch⟩ := ch.next
  obtain ⟨s3,⟨q,_,⟨r5,_,req⟩,out3⟩,ch⟩ := ch.next
  obtain ⟨w,⟨c4,_,⟨r6,_,rank⟩,out4⟩,ch⟩ := ch.next
  obtain ⟨z,op,ch⟩ := ch.next
  obtain ⟨c₀,cosets,ch⟩ := ch.next
  obtain ⟨c₁,cube,ch⟩ := ch.next
  obtain ⟨c₂,total,ch⟩ := ch.next
  obtain ⟨l,⟨c5,_,⟨_,_,out⟩,ret⟩,done⟩ := ch.next
  have hw : c2.arg 1 = .word 0 := by cases b <;> exact nonce.1.trans pow
  have hp : c2.arg 2 = (a.arg 4).get (nonceSlot b) := by cases b <;> exact nonce.2.1
  obtain ⟨zero,idle⟩ := idle hw (by cases b <;> exact out2 : Run library m fx
    (.body proofOfWork.id) c2 s1 s2)
  rw [hp] at zero
  refine ⟨r,t,h,u,v,w,z,d,left,hd,?_,child,⟨zero,s1,s2,s3,?_,idle,?_,?_⟩,end_extension op,⟨c₀,c₁,c₂,cosets,cube,total,?_⟩,?_⟩
  · cases b <;> exact ⟨args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,args.2.2.2.2.2.1,Eq.symm r3⟩
  · cases b <;> exact ⟨_,poly.1,poly.2.1,leaf out1⟩
  · cases b <;> exact ⟨q,⟨req.1,req.2.1⟩,Eq.symm r5,out3⟩
  · cases b <;> exact ⟨_,rank.1,Eq.symm r6,out4⟩
  · rw [← done.done]
    cases b <;> exact ⟨_,leaf ret⟩
  · cases b <;> exact out.1


def columnsSlot (b : Bool) : Nat := if b then 7 else 5
def proofsSlot (b : Bool) : Nat := if b then 8 else 6

structure Shape (b : Bool) (a : Call α) (r : Local α) : Prop where
  nonempty : (a.arg 2).len ≠ 0
  claims : (a.arg 3).len = (a.arg 2).len
  roots : ((a.arg 4).get 0).len = (a.arg 2).len
  groups : ((a.arg 4).get 1).len = (a.arg 2).len
  members : ((a.arg 4).get 2).len = (a.arg 2).len
  columns : ((a.arg 4).get (columnsSlot b)).len = (a.arg 2).len
  branches : ((a.arg 4).get (proofsSlot b)).len = (r 1).len
  rounds : (((a.arg 4).get (roundList b)).len + 1) % 2^64 = ((base b (a.arg 0)).get 2).len
  degree : ((a.arg 4).get (polySlot b)).len = shift ((base b (a.arg 0)).get 5).num
  deep : b = true → ((a.arg 4).get 3).len = (a.arg 2).len ∧
    ((a.arg 4).get 4).len = (a.arg 2).len ∧
    ((a.arg 4).get 5).len = ((base b (a.arg 0)).get 8).num - 2

def testResult (m : Model α) (a : Call α) (r : Local α) (g : Guard) :=
  g.admits (eval m a r g.expr).tag

private theorem different {x : Nat} (ok : ([0].contains x == false) = true) :
    x ≠ 0 := by rintro rfl; contradiction

private theorem equal {x y : Nat}
    (ok : ([1].contains (x != y).toNat == false) = true) : x = y := by
  apply Classical.byContradiction
  intro ne
  rw [bne_iff_ne.mpr ne] at ok
  contradiction

theorem shape (h : Record library m (whir b) a r t) : Shape b a r := by
  cases b
  · have u := plainChecks.tests (f := testResult m a r) h.control
    refine ⟨different ?_,equal ?_,equal ?_,equal ?_,equal ?_,equal ?_,equal ?_,equal ?_,equal ?_,?_⟩
    · exact u 1 (by decide +kernel) _ rfl
    · exact u 3 (by decide +kernel) _ rfl
    · exact u 9 (by decide +kernel) _ rfl
    · exact u 11 (by decide +kernel) _ rfl
    · exact u 13 (by decide +kernel) _ rfl
    · exact u 15 (by decide +kernel) _ rfl
    · exact u 17 (by decide +kernel) _ rfl
    · exact u 5 (by decide +kernel) _ rfl
    · exact u 7 (by decide +kernel) _ rfl
    · intro eq; contradiction
  · have u := liftChecks.tests (f := testResult m a r) h.control
    refine ⟨different ?_,equal ?_,equal ?_,equal ?_,equal ?_,equal ?_,equal ?_,equal ?_,equal ?_,
      fun _ => ⟨equal ?_,equal ?_,equal ?_⟩⟩
    · exact u 1 (by decide +kernel) _ rfl
    · exact u 3 (by decide +kernel) _ rfl
    · exact u 5 (by decide +kernel) _ rfl
    · exact u 7 (by decide +kernel) _ rfl
    · exact u 9 (by decide +kernel) _ rfl
    · exact u 15 (by decide +kernel) _ rfl
    · exact u 23 (by decide +kernel) _ rfl
    · exact u 17 (by decide +kernel) _ rfl
    · exact u 19 (by decide +kernel) _ rfl
    · exact u 11 (by decide +kernel) _ rfl
    · exact u 13 (by decide +kernel) _ rfl
    · exact u 21 (by decide +kernel) _ rfl


def plain (l : Nat) : Bool := l == 1 || l == 3

theorem sumchecks (off : a.arg 6 = .word 0)
    (run : Run library m fx (.body beep.id) a x y) :
    (a.arg 2).len = 0 ∧ ∃ c z, c.arg 1 = a.arg 1 ∧ c.arg 3 = a.arg 4 ∧
      c.arg 4 = a.arg 5 ∧ c.arg 2 = a.arg 3 ∧
      a.out = .fields [c.out,.fields [],.fields []] ∧ Run library m fx (.body quadraticSteps.id) c x z ∧ Returned fx z y := by
  have zero := (disabled off run.returns).1
  obtain ⟨r,t,h,order⟩ := decompose run
  have sub : Accepts (narrow beep.code beep.guards (HayateRustRounds.enabled true)) t := by
    refine accepts_narrow (f := fun g => g.admits (eval m a r g.expr).tag) ?_ h.control
    intro g _ e
    simpa only [zero,beq_self_eq_true] using admitted r off g e
  have test : confines (narrow beep.code beep.guards (HayateRustRounds.enabled true))
      plain (beep.reachable true) = true := by decide +kernel
  have good := confined test sub
  have no (l : Nat) (ne : l ≠ 1) (ne' : l ≠ 3) (s t' : S) :
      ¬Child library m fx beep.id a r t l s t' := by
    apply no_child
    intro e he eq
    have z := good _ he
    simp [eq,plain,ne,ne'] at z
  have ch := order beep.plan h.order
  obtain ⟨v,⟨c,_,⟨out,_,args⟩,core⟩,ch⟩ := ch.only (by
    intro l hl
    simp at hl
    exact no l (by omega) (by omega))
  obtain ⟨u,z,extra,⟨d,_,⟨_,_,val⟩,ret⟩,done⟩ := ch.until
  have eq := extra.absent (by
    intro l hl
    simp at hl
    exact no l (by omega) (by omega))
  rw [eq] at core
  rw [← done.done]
  have r1 : r 1 = c.out := out
  exact ⟨zero,c,u,args.1,args.2.2.1,args.2.2.2.1,args.2.1,by rw [← r1]; exact val.1 off,core,d,leaf ret⟩

def Reduction (m : Model α) (fx : Effects α S) (a : Call α) (fromVal out : Value α) (x y : S) :=
  let args := a.arg 1
  ((args.get 1).get 3).len = 0 ∧ ∃ c z, c.arg 1 = (args.get 1).get 5 ∧ c.arg 3 = args.get 2 ∧
    c.arg 4 = args.get 0 ∧ c.arg 2 = fromVal ∧ out = .fields [c.out,.fields [],.fields []] ∧
    Run library m fx (.body quadraticSteps.id) c x z ∧ Returned fx z y

theorem reduce (off : (a.arg 1).get 3 = .word 0)
    (call : Child library m fx (stepId b) a r t (sumSite b) x y) : Reduction m fx a ((r (shiftSite b)).get 0) (r (sumSite b)) x y := by
  obtain ⟨d,_,⟨res,_,args⟩,run⟩ := call
  have params : d.arg 1 = ((a.arg 1).get 1).get 5 ∧ d.arg 2 = ((a.arg 1).get 1).get 3 ∧
      d.arg 4 = (a.arg 1).get 2 ∧ d.arg 5 = (a.arg 1).get 0 ∧ d.arg 6 = (a.arg 1).get 3 ∧
      d.arg 3 = (r (shiftSite b)).get 0 ∧ r (sumSite b) = d.out := by
    cases b <;> exact ⟨args.1,args.2.1,args.2.2.2.1,args.2.2.2.2.1,args.2.2.2.2.2.1,args.2.2.1,res⟩
  obtain ⟨msg,extra,k,i,bee,init,out⟩ := params
  have check := sumchecks (m := m) (fx := fx) (x := x) (y := y) (bee.trans off)
    (by cases b <;> exact run)
  rw [msg,extra,k,i,init,← out] at check
  exact check


end FormalProof4FHE.HasteBoots.HayateRustOrdinary
