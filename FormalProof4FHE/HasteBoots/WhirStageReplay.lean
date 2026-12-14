module
public import FormalProof4FHE.HasteBoots.WhirStageWeights

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageReplay
open WhirStageWeights WhirPriorScalars WhirGamma WhirSharedMachine
open WhirAuxBatch (linTag foldTag betaTag add_ready)
open WhirSharedSumcheck (etaTag)
open WhirGoldFour (K)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
open scoped Classical
noncomputable section

variable {r n : ℕ} (profile : Digest)

/-- Lengths at the three earlier requests and selectors for what the
verifier can reconstruct from the prefix at each point. -/
structure Schedule (r n : ℕ) where
  L : ℕ
  B : ℕ
  C : ℕ
  plan : Fin r → Request
  roots : Input → WhirCacheAgreement.Commitments
  book : Input → View r → Book n
  last : Input → K → View r → End
  other : Input → View r → Other

variable (s : Schedule r n)

def first := (Fin.cons ⟨linTag,s.L⟩ s.plan : Fin (r+1) → Request)
def second := (Fin.cons ⟨foldTag,s.B⟩ (first s) : Fin (r+2) → Request)
def third := (Fin.cons ⟨betaTag,s.C⟩ (second s) : Fin (r+3) → Request)

def data (p : Input) (v : View (r+2)) :=
  let u := Fin.tail (Fin.tail v)
  let mid := back profile s.plan s.B u
  let z := Fin.tail v 0
  WhirStageWeights.data (s.book (p.take s.L) (back profile s.plan s.L mid))
    (s.last (p.take s.B) z mid) (s.other p u) z (v 0)

def restore (p : Input) (v : View (r+3)) :=
  (data profile s (p.take s.C) (back profile (second s) s.C (Fin.tail v)),v 0)

def commits (p : Input) := s.roots (p.take s.L)

structure Trace (u : World) (log : List Observation) (L B C : ℕ) where
  p : Input
  a : Input
  gap : Input
  b : Input
  gap' : Input
  c : Input
  gap'' : Input
  post : Input
  z : K
  g : K
  beta : K
  eta : K
  lp : p.length = L
  lm : (a ++ gap).length = B
  lb : (b ++ gap').length = C
  lin : completed profile linTag p a z (shared u) log
  fold : completed profile foldTag (a ++ gap) b g (shared u) log
  stage : completed profile betaTag (b ++ gap') c beta (shared u) log
  batch : completed profile etaTag (c ++ gap'') post eta (shared u) log

variable {u : World} {log : List Observation}

theorem shape {a b label : Input} {y : K}
    (done : completed profile label a b y (shared u) log) (suf : Input) :
    a.length ≤ b.length ∧ (b ++ suf).take a.length = a := by
  obtain ⟨_,_,hd,_⟩ := done
  obtain ⟨h,e⟩ := WhirRowReplay.extension profile label hd
  exact ⟨by omega,by rw [List.take_append_of_le_length (by omega),e]⟩

def values (t : Trace profile u log s.L s.B s.C) (v : View r) :=
  let w := back profile s.plan s.B (back profile s.plan s.C v)
  WhirStageWeights.data (s.book t.p (back profile s.plan s.L w))
    (s.last (t.a ++ t.gap) t.z w) (s.other (t.b ++ t.gap') (back profile s.plan s.C v)) t.z t.g

def vb (t : Trace profile u log s.L s.B s.C) (v : View r) : View (r+2) :=
  Fin.cons t.g (Fin.cons t.z (back profile s.plan s.C v))

def ve (t : Trace profile u log s.L s.B s.C) (v : View r) : View (r+3) :=
  Fin.cons t.beta (Fin.cons t.g (Fin.cons t.z v))

def midView (v : View r) := back profile s.plan s.B (back profile s.plan s.C v)
def earlyView (v : View r) := back profile s.plan s.L (midView profile s v)

structure Replayed (t : Trace profile u log s.L s.B s.C) (v : View r) : Prop where
  lin : Ready profile t.p s.plan u (earlyView profile s v)
  fold : Ready profile (t.a ++ t.gap) (first s) u (Fin.cons t.z (midView profile s v))
  beta : Ready profile (t.b ++ t.gap') (second s) u (vb profile s t v)
  eta : Ready profile (t.c ++ t.gap'') (third s) u (ve profile s t v)
  mid : (t.a ++ t.gap).take s.L = t.p
  prior : (t.b ++ t.gap').take s.L = t.p
  full : (t.c ++ t.gap'').take s.L = t.p
  fromBeta : data profile s (t.b ++ t.gap') (vb profile s t v) = values profile s t v
  fromEta : restore profile s (t.c ++ t.gap'') (ve profile s t v) = (values profile s t v,t.beta)

theorem replay (t : Trace profile u log s.L s.B s.C) (v : View r)
    (ready : Ready profile (t.c ++ t.gap'') s.plan u v) : Replayed profile s t v := by
  obtain ⟨la,pa⟩ := shape profile t.lin t.gap
  obtain ⟨lb,pb⟩ := shape profile t.fold t.gap'
  obtain ⟨lc,pc⟩ := shape profile t.stage t.gap''
  rw [t.lp] at pa
  rw [t.lm] at pb
  rw [t.lb] at pc
  have ep := t.lp
  have em := t.lm
  have eb := t.lb
  rw [List.length_append] at em eb
  have ab : s.L ≤ s.B := by simp only [List.length_append] at la lb; omega
  have bc : s.B ≤ s.C := by simp only [List.length_append] at la lb; omega
  have ce : s.C ≤ (t.c ++ t.gap'').length := by rw [List.length_append]; have := t.lb; omega
  have prev : (t.b ++ t.gap').take s.L = t.p := by
    have h := congrArg (List.take s.L) pb
    rwa [List.take_take,min_eq_left ab,pa] at h
  have end1 : (t.c ++ t.gap'').take s.L = t.p := by
    have h := congrArg (List.take s.L) pc
    rwa [List.take_take,min_eq_left (ab.trans bc),prev] at h
  have end2 : (t.c ++ t.gap'').take s.B = t.a ++ t.gap := by
    have h := congrArg (List.take s.B) pc
    rwa [List.take_take,min_eq_left bc,pb] at h
  have x := truncate profile ready s.C ce
  rw [pc] at x
  have y := truncate profile x s.B (t.lb.symm ▸ bc)
  rw [pb] at y
  have w := truncate profile y s.L (t.lm.symm ▸ ab)
  rw [pa] at w
  have enoughA : t.a.length ≤ s.B := by omega
  have enoughB : t.b.length ≤ s.C := by omega
  have enoughC : t.c.length ≤ (t.c ++ t.gap'').length := by simp
  have betaReady := add_ready profile (add_ready profile x t.lin t.lp
    ((enoughA.trans bc).trans t.lb.ge) prev) t.fold t.lm (enoughB.trans t.lb.ge) pb
  have etaReady := add_ready profile (add_ready profile (add_ready profile ready
    t.lin t.lp ((enoughA.trans bc).trans ce) end1)
    t.fold t.lm (enoughB.trans ce) end2) t.stage t.lb enoughC pc
  have atBeta : data profile s (t.b ++ t.gap') (vb profile s t v) = values profile s t v := by
    simp only [data,vb,Fin.tail_cons,Fin.cons_zero,prev,pb,values]
  refine ⟨w,add_ready profile y t.lin t.lp (enoughA.trans t.lm.ge) pa,betaReady,etaReady,
    pa,prev,end1,atBeta,?_⟩
  have a1 := t.lin
  have a2 := t.fold
  obtain ⟨_,_,h1,_⟩ := a1
  obtain ⟨_,_,h2,_⟩ := a2
  have s1 := (WhirRowReplay.extension profile linTag h1).1
  have s2 := (WhirRowReplay.extension profile foldTag h2).1
  rw [t.lp] at s1
  rw [t.lm] at s2
  have eq : back profile (second s) s.C (Fin.cons t.g (Fin.cons t.z v)) = vb profile s t v := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp only [vb,back,second,Fin.cons_zero,stop]
      rw [ite_eq_left (by omega)]
    · simp only [vb,back,second,first,Fin.cons_succ,Fin.cons_zero,stop]
      rw [ite_eq_left (by omega)]
    · simp only [vb,back,second,first,Fin.cons_succ]
  simp only [restore,ve,Fin.tail_cons,Fin.cons_zero,pc,eq,atBeta]

end
end FormalProof4FHE.HasteBoots.WhirStageReplay
