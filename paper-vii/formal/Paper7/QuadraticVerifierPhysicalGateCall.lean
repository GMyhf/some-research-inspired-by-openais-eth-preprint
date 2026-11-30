import Paper7.QuadraticVerifierPhysicalGateAnswer
import Paper7.CircuitLanguageResidueReadback

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SharedCircuit CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

theorem Board.Fits.mono (e : Board k) (v : Fin k→ℕ) (a b : ℕ) (h : a≤b) (f : e.Fits v a):e.Fits v b:=
  ⟨f.block.trans h,f.out.trans h,f.names.trans h,f.mat.trans h⟩
theorem completed (e : Board k) (row a b d : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (dim : s.Dimensions e v) (fit : e.Fits v (d.eval v)) (raw : s.Loaded e v m) (bounded : row.eval v≤e.T.eval v):
    let out:=rows 0 m ((call e row a b d).rows v)
    out ((port e d).eval v+1:ℕ)=s.probeBit (row.eval v) (a.eval v) (b.eval v) ∧ agree (d.eval v) out m:=by
  let S:=stage e row a b d;let C:=route e row d;let p:=port e d;let done_:=p.plus (.constant 1)
  let f:=finish e row a b d;let stage_:=rows 0 m (S.rows v);let m2:=rows 0 stage_ (C.rows v)
  have A:=ins e d v;have H:=sp e d v;have Z:=spEnd e d v
  have room:d.eval v≤p.eval v:=by change d.eval v≤(port e d).eval v;omega
  have dest:done_.eval v=p.eval v+1:=rfl
  have h:=stage_run e row a b d v m s dim fit raw
  have r:=routed e row d v stage_ s dim fit (raw.stable s e v m stage_ (d.eval v) dim fit h.2) bounded
  let key:=(s.values (row.eval v) (a.eval v) (b.eval v)) (s.target (row.eval v))
  have bit_:m2 (p.eval v)=key:=r.1.trans (h.1 _)
  have yes: (Formula.bit p).Yields v m2 (done_.eval v) key:=bit_yields p v m2 (by omega) bit_
  have neg:=binary_results (fun u _=>!u) _ _ yes (fixed_yields false v m2 (done_.eval v))
  have added:=binary_results (· ^^ ·) _ _ (sparse_value a b (e.W.plus row) v m2 (done_.eval v)) yes
  have value_:=lift_eq row e.T _ _ neg added
  change f.Yields v m2 (done_.eval v) _ at value_
  have k_:f.value v m2=s.probeBit (row.eval v) (a.eval v) (b.eval v):=by
    simpa only [Source.probeBit,Term.plus,Term.eval,Bin.eval,dim.cuts,dim.inputs] using value_.2
  obtain ⟨out,below⟩:=ResidueVerdict.formula (done_.eval v) f done_ v m2 value_.1 le_rfl m2 (fun _ _=>rfl)
  change (rows 0 m ((Family.seq (.seq S C) (f.source done_)).rows v) _=_) ∧ agree _ (rows 0 m ((Family.seq (.seq S C) (f.source done_)).rows v)) m
  simp only [Family.rows,rows_append]
  exact ⟨out.trans k_,fun i hi=>(below i (by omega)).trans ((r.2 i (by omega)).trans (h.2 i hi))⟩

def job (e : Board k) (row a b slot : Term k):Family k:=
  let d:=slot.plus (.constant 1)
  ResidueVerdict.copyBack (call e row a b d) ((port e d).plus (.constant 1)) slot

theorem one_job (e : Board k) (row a b slot : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (dim : s.Dimensions e v) (fit : e.Fits v (slot.eval v)) (raw : s.Loaded e v m) (bounded : row.eval v≤e.T.eval v):
    let out:=rows 0 m ((job e row a b slot).rows v)
    out (slot.eval v)=s.probeBit (row.eval v) (a.eval v) (b.eval v) ∧ agree (slot.eval v) out m:=by
  let d:=slot.plus (.constant 1)
  have room:slot.eval v≤d.eval v:=Nat.le_succ _
  have got:=ResidueVerdict.back (slot.eval v) (call e row a b d) ((port e d).plus (.constant 1)) slot v m
    (s.probeBit (row.eval v) (a.eval v) (b.eval v)) (by
      intro old same
      have result:=completed e row a b d v old s dim (fit.mono e v _ _ room) (raw.stable s e v m old _ dim fit same) bounded
      exact ⟨result.1,fun i hi=>result.2 i (hi.trans_le room)⟩)
  exact got m (fun _ _=>rfl)

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.one_job
