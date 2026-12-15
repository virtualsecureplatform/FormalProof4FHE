module
public import FormalProof4FHE.HasteBoots.WhirStageRows

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageTrial
open WhirGoldFour (K)
open WhirDeltaParent (Parent Observed child)
open WhirCacheAgreement (Commitments All oldAt)
open WhirSharedMachine (shared history)
open WhirMerkleCache (cache)
open WhirMultiProof (Cache)
open WhirBatchBridge (Data Mask packet)
open WhirPriorScalars (Request View Ready)
open WhirEtaBase (Extraction)
open WhirOodBinding (Config)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open WhirOtp (Memory)
open WhirJointWeights (Forms)
open WhirJointBatch (main)
open WhirLiftCache (Groups words)
open WhirJointWeights.Simultaneous (bad)
open WhirGkrMemory (Source reader)
open WhirGamma (completed)
open scoped Classical
noncomputable section

variable {g r h a : ℕ} {S R : Type}

structure Plan (r h : ℕ) where
  size : Input → ℕ
  prior : (pre : Input) → Fin (size pre) → Request
  active : Parent → Cache → (pre : Input) → View (size pre) → Fin r → Prop
  forms : Parent → Cache → (pre : Input) → View (size pre) → Forms h
  claims : Parent → Cache → (pre : Input) → View (size pre) → Memory → Fin r → Fin (h+1) → K

def degree (r h : ℕ) := LiftWhirAndGkr.bjListSize 19 1 * (if r = 0 then 0 else h)

variable (groups : Parent → Groups g r) (plan : Plan r h)
def source : Source 1 (degree r h) where
  size := plan.size
  plan := plan.prior
  decode p old pre v _ mem :=
    ⟨bad main (words (groups p) 19 1 old) (plan.active p old pre v)
        (plan.forms p old pre v) (plan.claims p old pre v mem),
      WhirJointWeights.Simultaneous.count _ _ _ _ _⟩

variable (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) (cfg : Config 15 2 13 106 a)

def cost (q g r h : ℕ) :=
  WhirForkCache.budget q + WhirLiftFreeze.cost q g 19 +
    WhirGkrTrials.cost q (1 * 2^36) (degree r h)

def Clean (tag : Input) (u : World) :=
  ∀ (p : Parent), p.early.length = index → Observed pr p u step start q →
  ∀ pre post x, (child pr p u).input <+: pre →
  completed pr tag pre post x (shared u) (history step q start u).2 →
  ∀ (v : View (plan.size pre)), Ready pr pre (plan.prior pre) u v →
  ∀ (c : Commitments) (late : Cache) (data : Data) (beta : K) (mask : Mask),
  c.ctx = ctx → c.roots 0 = p.aux → All c late (cache step start q u) →
  ∀ e : Extraction ((packet c late data beta mask).frame cfg),
  let old := oldAt step start q pr tag pre u
  ¬ bad main (words (groups p) 19 1 (cache step start q u)) (plan.active p old pre v)
      (plan.forms p old pre v) (plan.claims p old pre v (e.base 0)) x

theorem protect (tag : Input) :
    ∃ exc : Set World, law exc ≤ cost q g r h ∧
      ∀ u ∉ exc, Clean groups plan step start q pr ctx index cfg tag u := by
  obtain ⟨x,sx,hx⟩ := WhirGkrMemory.protect step start q pr tag ctx index
  obtain ⟨y,sy,hy⟩ := WhirLiftFreeze.freeze step start q pr groups index 19 1
  obtain ⟨z,sz,hz⟩ := WhirGkrTrials.trials step start pr q
    (reader step start q pr tag ctx index cfg (source groups plan))
  refine ⟨(x ∪ y) ∪ z,(measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add sx sy)) sz),?_⟩
  intro u out p len obs pre post gamma pref done v ready c late data beta mask domain root held e old
  have frozen := hy u (fun f => out (.inl (.inr f))) p len obs tag pre pref
  let test := (source groups plan).decode p old pre v 0 (e.base 0)
  have matched : WhirGkrMemory.Matches step start q pr tag p u (source groups plan)
      pre (e.base 0) test := by
    obtain ⟨N,stable⟩ := WhirPriorScalars.stable pr pre (plan.prior pre) u v ready
    refine ⟨N,fun f hf => ⟨0,?_⟩⟩
    change (source groups plan).decode p old pre
      (WhirPriorScalars.scan pr f pre (plan.prior pre) u).run.1 0 (e.base 0) = test
    rw [stable f hf]
  have listed := WhirGkrMemory.listed step start q pr tag p u ctx index cfg (source groups plan)
    (hx u (fun f => out (.inl (.inl f)))) len obs pref done domain root held e matched
  have safe := hz u (fun f => out (.inr f)) pre post gamma done _
    (WhirGkrTrials.listed _ _ _ _ _ listed)
  rw [← frozen]
  exact safe

open WhirStageRows (Stage Packet forms sent)
open WhirLiftPhysical (tag)

def betaTag := utf8 "LiftWHIR deferred stage beta v1"

variable {p t : ℕ}
abbrev Decode (p r h : ℕ) := Parent → Cache → Input → Stage p r h
abbrev Assemble (r t : ℕ) := Parent → Cache → Input → K → Packet r t

def gammaPlan (decode : Decode p r h) : Plan r h where
  size _ := 0
  prior _ := Fin.elim0
  active par old pre _ := WhirStageRows.active (decode par old pre)
  forms par old pre _ := forms (decode par old pre)
  claims par old pre _ := sent (decode par old pre)

def betaPlan (back : Input → ℕ) (assemble : Assemble r t) : Plan r t where
  size _ := 1
  prior pre _ := ⟨tag,back pre⟩
  active _ _ _ _ _ := True
  forms par old pre v := (assemble par old pre (v 0)).weights
  claims par old pre v := (assemble par old pre (v 0)).read

theorem replay {u : World} {pre post next : Input} {gamma : K}
    (done : completed pr tag pre post gamma (shared u) (history step q start u).2)
    (ext : post <+: next) :
    Ready pr next (fun _ : Fin 1 => ⟨tag,pre.length⟩) u (fun _ => gamma) := by
  obtain ⟨f,st,hd,hz,_⟩ := done
  obtain ⟨sz,old⟩ := WhirRowReplay.extension pr tag hd
  have bound := ext.length_le
  have le : pre.length + WhirRowReplay.stride pr tag ≤ next.length := by omega
  intro i
  simp only [WhirPriorScalars.stop,le,↓reduceIte]
  obtain ⟨s,rfl⟩ := ext
  rw [List.take_append_of_le_length (show pre.length ≤ post.length by omega),old]
  exact ⟨f,st,_,hd,hz⟩

open WhirLiftBatch (Row)
open WhirGamma (chain firstTag secondTag)
open WhirRowSearch (multiLabel)
open WhirAgreement (mix)
open WhirJointWeights (compress)
open WhirJointSource (Placement physical Layout Fits)
open WhirStageRows (Installed Registered aggregate)
open WhirGkrBooks (Located schema Schema)
open WhirGkrTree (Identity)
open WhirLiftPhysical (tables)
open WhirJointBatch (Measured)

variable {m : ℕ}
structure Run (m : ℕ) where
  len : ℕ
  w : Input → ℕ → K
  alpha : Input → Fin 2 → K
  init : Input → Row (2^20)
  rows : Input → ℕ → Row (2^20)

variable (run : Run m) (decode : Decode p r h) (back : Input → ℕ) (assemble : Assemble r t)
/-- A discrepancy in a registered row requires a present record in
some decoding. This predicate is fixed independently of the oracle. -/
def Active := ∃ par old pre i, WhirStageRows.active (decode par old pre) i

def Safe (u : World) :=
  (Active decode →
    Clean groups (gammaPlan decode) step start q pr ctx index cfg tag u ∧
    Clean groups (betaPlan back assemble) step start q pr ctx index cfg betaTag u) ∧
  ∀ (pre last suffix post final : Input) (t : Fin m → K) (g h : K),
      pre.length = run.len →
      chain pr multiLabel (shared u) (history step q start u).2 last m pre t →
      completed pr firstTag (last ++ suffix) post g (shared u) (history step q start u).2 →
      completed pr secondTag post final h (shared u) (history step q start u).2 →
      let v := fun i : Fin m => run.rows pre i.val
      WhirLiftBatch.inner 18 228 main.cert.A main.xs (run.w pre) (run.alpha pre) (run.init pre + mix v t) g h →
        WhirJointBatch.Joint 18 228 main.cert.A main.xs (run.w pre) (run.alpha pre) (run.init pre) v

def budget (q g r h t : ℕ) :=
  cost q g r h + cost q g r t + (q : ENNReal) * (1 / 2^183)

theorem safe :
    ∃ exc : Set World, law exc ≤ budget q g r h t ∧
      ∀ u ∉ exc, Safe groups step start q pr ctx index cfg run decode back assemble u := by
  obtain ⟨x,sx,hx⟩ := protect groups (gammaPlan decode) step start q pr ctx index cfg tag
  obtain ⟨y,sy,hy⟩ := protect groups (betaPlan back assemble) step start q pr ctx index cfg betaTag
  obtain ⟨z,sz,hz⟩ := WhirJointBatch.main_sound step start pr run.len q m run.w run.alpha run.init run.rows
  refine ⟨(x ∪ y) ∪ z,(measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add sx sy))
      (sz.trans (WhirLiftBatch.numeric q (by decide)))),?_⟩
  exact fun u out => ⟨fun _ => ⟨hx u (fun e => out (.inl (.inl e))),hy u (fun e => out (.inl (.inr e)))⟩,
    hz u (fun e => out (.inr e))⟩

open WhirParameters (goldExt4Size)

theorem numeric (q g r h t : ℕ) (hq : q ≤ 2^128) (hg : g ≤ 2^64) (hr : r = 0 ∨ h+t ≤ 2^48) :
    budget q g r h t ≤ (q : ENNReal) * (1 / 2^135) := by
  have cap : (1 * 2^36) * degree r h + (1 * 2^36) * degree r t ≤ 2^120 := by
    unfold degree
    by_cases empty : r = 0
    · simp [empty]
    rw [ite_eq_right empty,ite_eq_right empty,← mul_add,← mul_add]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hr.resolve_left empty))).trans
      (by decide +kernel)
  have cast : (((1 * 2^36) * degree r h + (1 * 2^36) * degree r t : ℕ) : ENNReal) ≤ 2^120 :=
    by exact_mod_cast cap
  let a := WhirForkCache.budget q + WhirLiftFreeze.cost q g 19
  have bound := add_le_add (WhirForkCache.numeric q hq) (WhirLiftFreeze.group_bound q g hg hq)
  unfold budget cost WhirGkrTrials.cost
  rw [add_add_add_comm a _ a _,← mul_add,← ENNReal.add_div,← Nat.cast_add]
  refine (add_le_add (add_le_add (add_le_add bound bound)
    (mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right cast _) bot_le)) le_rfl).trans ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have nz : (goldExt4Size : ENNReal) ≠ 0 := by exact_mod_cast (by decide +kernel : goldExt4Size ≠ 0)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast]
  norm_num [goldExt4Size,WhirParameters.goldilocksPrime]

/-- When the decoder cannot supply a record, only the joint batch
measurement is required. The two challenge degrees are unrestricted. -/
theorem bounded (hq : q ≤ 2^128) (hg : g ≤ 2^64)
    (fits : Active decode → h+t ≤ 2^48) :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^135) ∧
      ∀ u ∉ exc, Safe groups step start q pr ctx index cfg run decode back assemble u := by
  by_cases live : Active decode
  · obtain ⟨exc,sz,ok⟩ := safe groups step start q pr ctx index cfg run decode back assemble
    exact ⟨exc,sz.trans (numeric q g r h t hq hg (.inr (fits live))),ok⟩
  obtain ⟨exc,sz,ok⟩ := WhirJointBatch.main_sound step start pr run.len q m run.w run.alpha run.init run.rows
  refine ⟨exc,(sz.trans (WhirLiftBatch.numeric q (by decide))).trans ?_,
    fun u out => ⟨fun hit => (live hit).elim,ok u out⟩⟩
  exact mul_le_mul_of_nonneg_left (ENNReal.div_le_div_left
    (pow_le_pow_right₀ (by norm_num) (by decide : 135 ≤ 183)) _) bot_le

variable {s : WhirLookupRegistration.Setup} {n l : ℕ} {u : World}
    {c : WhirGkrLayout.Chain s n l} {data : WhirGkrTerminal.Data s}
    {z : WhirLiftSource.Lift c data} {comm : Commitments} {late : Cache}
    {packData : Data} {b : K} {mask : Mask}
    {step start q pr ctx index groups run back assemble}

theorem verify (decode : Decode data.shape.extra r h)
    (ok : Safe groups step start q pr ctx index cfg run decode back assemble u)
    (domain : comm.ctx = ctx) (held : All comm late (cache step start q u))
    (e : Extraction ((packet comm late packData b mask).frame cfg))
    (desc : Parent → Schema s) (layout : Parent → Layout s r 18) (aux : Memory)
    (result : WhirLiftFreeze.Result (WhirJointBatch.source desc layout groups)
      pr step start q index u comm c data z (e.base 0) aux) :
    ∃ par first final, Located pr step start q index u comm c par first final ∧
      ∀ pos : Placement c data z r 18, desc par = schema data → Fits c data z pos (layout par) →
      ∀ gp gn gamma bp bn beta, (child pr par u).input <+: gp →
      completed pr tag gp gn gamma (shared u) (history step q start u).2 →
      gn <+: bp → back bp = gp.length →
      completed pr betaTag bp bn beta (shared u) (history step q start u).2 →
      let st := decode par (oldAt step start q pr tag gp u) gp
      let packet' := assemble par (oldAt step start q pr betaTag bp u) bp gamma
      Registered st pos →
      ∀ stage, Installed st packet' gamma stage →
      ∀ (pre last suffix next post : Input) (coeff : Fin m → K) (x y : K),
      pre.length = run.len → run.w pre = compress packet'.weights beta →
      chain pr multiLabel (shared u) (history step q start u).2 last m pre coeff →
      completed pr firstTag (last ++ suffix) next x (shared u) (history step q start u).2 →
      completed pr secondTag next post y (shared u) (history step q start u).2 →
      let v := fun i : Fin m => run.rows pre i.val
      WhirLiftBatch.inner 18 228 main.cert.A main.xs (run.w pre) (run.alpha pre)
        (run.init pre + mix v coeff) x y →
      ∀ Y : Fin r → Row (2^20), (∀ i, Y i = run.init pre ∨ ∃ j, Y i = v j) →
      (∀ i, (Y i).1 = words (groups par) 19 1 (cache step start q u) i) →
      (∀ i, (Y i).2.1 = (aggregate (packet'.claims i) beta).read (e.base 0)) →
      ∃ vals tails, Measured 18 (run.w pre) (run.alpha pre) Y vals tails ∧
        Identity c data (tables c data z (physical c data z pos vals)) (e.base 0) aux := by
  obtain ⟨par,fst,final,loc,good⟩ := result
  refine ⟨par,fst,final,loc,?_⟩
  intro pos hs hl gp gn gamma bp bn beta pref draw ext lenBack drawB st pkt reg stage installed
    pre last suffix next post coeff x y len weights runs one two v innerOk Y members link sentEq
  have joint := ok.2 pre last suffix next post coeff x y len runs one two innerOk
  obtain ⟨vals,tails,deg,agree,valid⟩ :=
    WhirJointBatch.extract main (groups par) _ (fun _ => ⟨_,rfl⟩) joint Y members link
  refine ⟨vals,tails,valid,?_⟩
  rw [weights] at valid
  by_contra bad
  obtain ⟨i,j,k,ne⟩ := good pos vals tails hs hl deg agree bad
  obtain ⟨_,_,rows⟩ := reg i
  obtain ⟨v,present,_⟩ := rows j
  obtain ⟨left,right⟩ := ok.1 ⟨par,_,gp,pos.row i j,v,present⟩
  have first := left par loc.1 loc.2.2.1 gp gn gamma pref draw (fun _ => 0)
    (fun i => Fin.elim0 i) comm late packData b mask domain loc.2.1 held e
  have gpfx : gp <+: gn := by
    obtain ⟨_,_,hd,_⟩ := draw
    exact (WhirRowReplay.extension pr tag hd).2 ▸ List.take_prefix gp.length gn
  have ready : Ready pr bp ((betaPlan back assemble).prior bp) u (fun _ => gamma) := by
    change Ready pr bp (fun _ : Fin 1 => ⟨tag,back bp⟩) u (fun _ => gamma)
    rw [lenBack]
    exact replay step start q pr draw ext
  have second := right par loc.1 loc.2.2.1 bp bn beta (pref.trans (gpfx.trans ext)) drawB
    _ ready comm late packData b mask domain loc.2.1 held e
  exact ne (WhirStageRows.resolve st pos reg (e.base 0) pkt gamma beta stage installed deg agree
    first second (fun a => (valid a).1.trans (sentEq a)) i j k)

end
end FormalProof4FHE.HasteBoots.WhirStageTrial
