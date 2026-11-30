import Paper7.DNNFOriginalPublicGateChildren
import Paper7.DNNFOriginalPublicGateQueries

/-! A missing child has the zero binary word, including when node zero
is a valid node. Scanning the observed one-hot roots yields the exact
child and root binary input bits of the original nice-plan compiler. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

theorem option_bound (P : RecordPlan Bool a w) (t : Fin P.layout.count) (b : Bool) (x : ℕ)
    (found:childOption P t b=some x):x<P.layout.count:=by
  unfold childOption at found
  obtain ⟨j,_,rfl⟩:=Option.map_eq_some_iff.mp found
  exact (Nat.sub_le _ _).trans_lt t.isLt

theorem optional_digit (N j : ℕ) (opt : Option ℕ) (ok:∀x,opt=some x→x<N):
    (List.finRange N).any (fun u=>decide (opt=some u.val) && u.val.testBit j)=(opt.getD 0).testBit j:=by
  cases opt with
  | none=>simp
  | some z=>
    have low:z<N:=ok z rfl
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq,Option.getD_some]
    exact ⟨fun ⟨u,eq,b⟩=>eq ▸ b,fun b=>⟨⟨z,low⟩,rfl,b⟩⟩

def childBit (p : Ports (Term d)) (i : Term d) (side : Bool) (j : Term d):Formula d:=
  .any p.n (.binary (· && ·) (oneSide p.up i.up (last d) side) (known p.up j.up (last d)))
def rootBit (p : Ports (Term d)) (j : Term d):Formula d:=known p j (p.n.minus (.constant 1))

theorem child_pin {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (h:Data (p.values v) P mem)
    (i j : Term d) (t : Fin P.layout.count) (side : Bool) (pos : ℕ) (hi:i.eval v=t.val) (hj:j.eval v=pos) (small:pos<p.bound.eval v):
    (childBit p i side j).Yields v mem (p.end_.eval v) ((child P t side).val.testBit pos):=by
  let opt:=childOption P t side
  have eq:(child P t side).val=opt.getD 0:=rfl
  rw [eq,←optional_digit P.layout.count pos opt (option_bound P t side)]
  apply some_fin p.n _ v mem _ P.layout.count _ h.nodes
  intro u
  let v':=extend v u.val
  have ix:i.up.eval v'=t.val:=(Term.lifted ..).trans hi
  have jx:j.up.eval v'=pos:=(Term.lifted ..).trans hj
  have value_:=option_value (h.up u.val) i.up (last d) t u side ix (last_value ..)
  have space:=size_bounds h
  have b:p.up.bound.eval v'=p.bound.eval v:=Term.lifted .. 
  have numeric:=known_value (h.up u.val) j.up (last d) (by rw [show j.up.eval v'=pos from jx,b];exact small)
    (by rw [show (last d).eval v'=u.val from last_value v u.val,b];have e:P.layout.count<p.bound.eval v:=space.1;omega)
  change (known p.up j.up (last d)).Yields v' mem _ _ at numeric
  rw [jx,last_value] at numeric
  have result_:=binary_results (· && ·) _ _ value_ numeric
  change (Formula.binary _ _ _).Yields v' mem (p.end_.eval v) _
  rw [show p.up.end_.eval (extend v u.val)=p.end_.eval v from Term.lifted ..] at result_
  exact result_

theorem root_pin {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (h:Data (p.values v) P mem)
    (j : Term d) (small:j.eval v<p.bound.eval v):
    (rootBit p j).Yields v mem (p.end_.eval v) ((P.layout.count-1).testBit (j.eval v)):=by
  have count:p.n.eval v=P.layout.count:=h.nodes
  have num:(p.n.minus (.constant 1)).eval v=P.layout.count-1:=by change p.n.eval v-1=_;rw [count]
  have space:P.layout.count<p.bound.eval v:=(size_bounds h).1
  have b:=known_value h j (p.n.minus (.constant 1)) small (by rw [num];omega)
  rwa [num] at b

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.child_pin
