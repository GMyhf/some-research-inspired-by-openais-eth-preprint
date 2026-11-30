import Paper7.CircuitFeedbackEvaluationPoint

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Point
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Relativized CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def loadBits (s:Point k):Family k:=.seq (gather s.U s.cut s.cutRank s.cutWord s.work)
  (.seq (gather s.W s.priv s.privRank s.privWord s.q) (merge s.W s.work s.q s.inputBank))
theorem loaded (s:Point k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)) (o:Fin g) (a r:ℕ)
    (dims:Sizes s v w g) (known:Data s v m p X b o a r) (capacity:visible X≤s.K.eval v) (height:dimension p X b≤s.H.eval v):
    let out:=rows 0 m ((loadBits s).rows v)
    (∀j:Signal w g,out (s.work.eval v+addr j:ℕ)=signalBit X a j) ∧
    (∀i:Fin w,out (s.inputBank.eval v+i.val:ℕ)=primary p X b a r i) ∧ agree (s.work.eval v) out m:=by
  obtain ⟨u,qb,ib,_,_,_⟩:=geometry s v w g dims
  let first_:=rows 0 m ((gather s.U s.cut s.cutRank s.cutWord s.work).rows v)
  let second:=rows 0 first_ ((gather s.W s.priv s.privRank s.privWord s.q).rows v)
  obtain ⟨pub,kept⟩:=gathered s.U s.cut s.cutRank s.cutWord s.work v m (encodedCut X) (w+g) (digits _ a)
    u dims.cut dims.cr dims.cw known.cut known.cr (fun i=>known.cw ⟨i.val,i.isLt.trans_le capacity⟩)
  have from1:=data_kept dims known kept
  obtain ⟨hid,same⟩:=gathered s.W s.priv s.privRank s.privWord s.q v first_ (privateBits p X b) w (digits _ r)
    dims.wi (dims.priv.trans (by rw [qb];omega)) (dims.pr.trans (by rw [qb];omega)) (dims.pw.trans (by rw [qb];omega))
    from1.priv from1.pr (fun i=>from1.pw ⟨i.val,i.isLt.trans_le height⟩)
  have sectors (i:Signal w g):second (s.work.eval v+addr i:ℕ)=signalBit X a i:=
    (same _ (by have:=addr_lt i;omega)).trans (pub (signalOrder i))
  obtain ⟨all_,keep⟩:=merged s.W s.work s.q s.inputBank v second w (privateBit p X b r) (fun i=>signalBit X a (.inl i))
    dims.wi ib.ge (by omega) hid (fun i=>sectors (.inl i))
  simp only [loadBits,Family.rows,rows_append]
  exact ⟨fun j=>(keep _ (by have:=addr_lt j;omega)).trans (sectors j),all_,
    fun i hi=>(keep _ (by omega)).trans ((same _ (by omega)).trans (kept _ hi))⟩

def trial (s:Point k):Family k:=
  let verdict:=quiet s.G s.home (s.cut.plus s.W) (s.work.plus s.W) s.stack (s.named.plus s.W)
  let canonical:=padding s.H s.W s.privRank s.privWord
  .seq (loadBits s) (.seq (runGates s.W s.G s.B s.start s.home s.work s.inputBank s.block)
    ((binary (· && ·) canonical verdict:Formula k).source s.flag))

theorem sampled (s:Point k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)) (o:Fin g) (a r:ℕ)
    (dims:Sizes s v w g) (known:Data s v m p X b o a r) (capacity:visible X≤s.K.eval v) (height:dimension p X b≤s.H.eval v)
    (rfit:r<2^s.H.eval v):
    let out:=rows 0 m ((trial s).rows v);out (s.flag.eval v)=vote p X o b a r ∧ agree (s.work.eval v) out m:=by
  obtain ⟨u,qb,ib,bb,ss,ff⟩:=geometry s v w g dims
  let m1:=rows 0 m ((loadBits s).rows v);let m2:=rows 0 m1 ((runGates s.W s.G s.B s.start s.home s.work s.inputBank s.block).rows v)
  obtain ⟨bits,inputs,kept⟩:=loaded s v m p X b o a r dims known capacity height
  have init:=data_kept dims known kept
  obtain ⟨values,keep⟩:=traced s.W s.G s.B s.start s.home s.work s.inputBank s.block v m1 p X b a r dims.wi dims.gs dims.cap
    (dims.body.trans (by omega)) (dims.gh.trans (by omega)) (by omega) (by omega) init.body init.gh bits inputs
  have same:agree (s.work.eval v) m2 m:=fun i hi=>(keep i (by omega)).trans (kept i hi)
  have data_:=data_kept dims known same
  have slot:s.work.eval v≤s.flag.eval v:=by omega
  have check_:=test_trace s.W s.G s.home s.cut s.work s.stack s.named v m2 (s.flag.eval v) p X o b a r dims.wi dims.gs
    (dims.gh.trans slot) (dims.cut.trans slot) (by omega) (by omega) (dims.no_.trans slot) data_.gh data_.cut
    (fun t=>(keep _ (by have:=addr_lt t;omega)).trans (bits t)) values data_.no_
  have checkPad:=padded s.H s.W s.privRank s.privWord v m2 (s.flag.eval v) r (privateBits p X b) rfit
    (dims.wi ▸ dims.hfit) (by rw [dims.wi];exact dims.pr.trans slot) (by have:=dims.pw;have:=dims.hfit;omega) (by rw [dims.wi];exact data_.pr) data_.pw
  have good:=binary_results (· && ·) _ _ checkPad check_
  rw [dims.wi] at good
  obtain ⟨written,past⟩:=ResidueVerdict.formula (s.flag.eval v) _ s.flag v m2 good.1 le_rfl m2 (fun _ _=>rfl)
  simp only [trial,Family.rows,rows_append];exact ⟨written.trans good.2,fun i hi=>(past _ (hi.trans_le slot)).trans (same _ hi)⟩

end Paper7.CircuitBlocks.Feedback.Evaluation.Point
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Point.sampled

