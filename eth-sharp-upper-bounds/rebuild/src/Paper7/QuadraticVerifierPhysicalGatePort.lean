import Paper7.QuadraticVerifierPhysicalGateEvaluator

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open CircuitLanguages.Preparation
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def atWire (base G j : Term k):=(base.plus ((.constant 6:Term k).times (G.minus (j.plus (.constant 1))))).plus (.constant 4)
theorem atWire_value (base G j : Term k) (v : Fin k→ℕ):(atWire base G j).eval v=ExplicitFile.index_ (base.eval v) (G.eval v) (j.eval v):=by
  simp only [atWire,Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval,ExplicitFile.index_]
theorem indexBound (base g j : ℕ) (hg : 0<g):ExplicitFile.index_ base g j<base+6*g:=by
  have prior:g-(j+1)<g:=by omega
  unfold ExplicitFile.index_;omega

def pick (G B ptr base shift count_ dst : Term k):Family k:=
  let address:=(last k).minus shift.up
  (ExplicitStack.Test.locate ptr B count_ (.bit (atWire base.up G.up address))).code dst

theorem typed_pick (G B ptr base shift count_ dst : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (q : Fin (G.eval v))
    (size : count_.eval v≤dst.eval v) (field : ptr.eval v+B.eval v≤dst.eval v) (use_ : base.eval v+6*G.eval v≤dst.eval v)
    (named : ExplicitAddress.numeric m (ptr.eval v) (B.eval v)=shift.eval v+q.val) (can : shift.eval v+q.val<count_.eval v):
    let out:=rows 0 m ((pick G B ptr base shift count_ dst).rows v)
    out (dst.eval v)=m (ExplicitFile.index_ (base.eval v) (G.eval v) q.val) ∧ agree (dst.eval v) out m:=by
  let addr:=(last k).minus shift.up
  let tab:=Formula.bit (atWire base.up G.up addr)
  let test:=ExplicitStack.Test.locate ptr B count_ tab
  have addr_eq (h : ℕ):addr.eval (CounterCode.Stmt.Emitter.extend v h)=h-shift.eval v:=by simp only [addr,Term.minus,Term.eval,Bin.eval,last_value,Term.lifted]
  have mid (h : ℕ):(atWire base.up G.up addr).eval (CounterCode.Stmt.Emitter.extend v h)=ExplicitFile.index_ (base.eval v) (G.eval v) (h-shift.eval v):=by
    rw [atWire_value,addr_eq,Term.lifted,Term.lifted]
  have safe:test.safe v (dst.eval v):=by
    refine ⟨field,size,?_⟩
    intro h _;change (atWire base.up G.up addr).eval _<_
    rw [mid];exact (indexBound _ _ _ (Nat.zero_lt_of_lt q.isLt)).trans_le use_
  obtain ⟨bit_,keep⟩:=test.actual dst v m safe m (fun _ _=>rfl)
  change _=(decide (ExplicitAddress.numeric m _ _<count_.eval v) && tab.value _ m) at bit_
  simp only [named,decide_eq_true can,Bool.true_and,tab,UniformTableau.bit_value,mid,Nat.add_sub_cancel_left] at bit_
  exact ⟨bit_,keep⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.typed_pick
