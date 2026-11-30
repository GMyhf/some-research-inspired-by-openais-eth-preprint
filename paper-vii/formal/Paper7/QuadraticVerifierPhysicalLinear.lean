import Paper7.QuadraticVerifierPhysicalColumns
import Paper7.QuadraticVerifierPhysicalInspect

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

theorem bounded (N : Term k) (body : Formula (k+1)) (v : Fin k→ℕ) (mem : ℤ→Bool) (dst n : ℕ)
    (f : Fin n→Bool) (len:N.eval v=n)
    (all_:∀i : Fin n,body.Yields (CounterCode.Stmt.Emitter.extend v i.val) mem dst (f i)):
    (Formula.any N body).Yields v mem dst (decide (∃i,f i=true)):=by
  have a:=some_fin N body v mem dst n f len all_
  refine ⟨a.1,a.2.trans ?_⟩;apply Bool.eq_iff_iff.mpr;simp [List.any_eq_true]

theorem read_constant (start : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n)
    (record:Stored mem bound (start.eval v) q):(.bit start : Formula k).Yields v mem bound (Tape.bit q.c):=by
  have h:=record 0 (by unfold polyCells;omega)
  apply bit_yields
  · simpa only [Nat.add_zero] using h.1
  · simpa only [Nat.add_zero,Tape.atCell,if_pos rfl] using h.2

def directed (N start i j : Term k):Formula k:=.bit (start.plus (cell N i j))
theorem directed_value (N start i j : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n) (I J : Fin n)
    (record:Stored mem bound (start.eval v) q) (dim:N.eval v=n) (hi:i.eval v=I.val) (hj:j.eval v=J.val):
    (directed N start i j).Yields v mem bound (Tape.bit (q.q I J)):=by
  have addr:(cell N i j).eval v=Tape.quadAddr I J:=by rw [cell_eval,dim,hi,hj];rfl
  have read_:=stored_bit start (cell N i j) v mem bound q record (addr ▸ Tape.quadAddr_lt I J)
  rw [addr,Tape.at_quad] at read_;exact read_

def lin (start i : Term k):Formula k:=.bit (start.plus ((.constant 1 : Term k).plus i))
theorem lin_value (start i : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n) (I : Fin n)
    (record:Stored mem bound (start.eval v) q) (hi:i.eval v=I.val):
    (lin start i).Yields v mem bound (Tape.bit (q.l I)):=by
  let j:Term k:=(.constant 1 : Term k).plus i
  have addr:j.eval v=1+I.val:=by change 1+i.eval v=1+I.val;rw [hi]
  have inside:j.eval v<polyCells n:=by rw [addr];unfold polyCells;have l:=I.isLt;omega
  have rd:=stored_bit start j v mem bound q record inside
  rw [addr] at rd;exact ⟨rd.1,rd.2.trans (by simp [Tape.atCell,I.isLt])⟩

def slope (N start i : Term k):Formula k:=binary Bool.xor (lin start i) (directed N start i i)
theorem slope_value (N start i : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n) (I : Fin n)
    (record:Stored mem bound (start.eval v) q) (dim:N.eval v=n) (hi:i.eval v=I.val):
    (slope N start i).Yields v mem bound (Tape.bit ((affinePart q).l I)):=by
  have eq:=binary_results Bool.xor _ _ (lin_value start i v mem bound q I record hi) (directed_value N start i i v mem bound q I I record dim hi hi)
  simpa only [slope,affinePart,affine_l,Tape.bit_add] using eq

def linearPivot (N start i : Term k):Formula k:=
  let j:=last k
  let earlier_:=Formula.any N (whenLT j i.up (slope N.up start.up j) (.fixed false))
  binary (fun x y=>x && !y) (slope N start i) earlier_

theorem linear_value (N start i : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n) (I : Fin n)
    (record:Stored mem bound (start.eval v) q) (dim:N.eval v=n) (hi:i.eval v=I.val):
    (linearPivot N start i).Yields v mem bound (decide (QuadraticVerifier.pivot (affinePart q)=some I)):=by
  let f:=fun j : Fin n=>if j<I then Tape.bit ((affinePart q).l j) else false
  have earlier_:=bounded N _ v mem bound n f dim (fun j=>by
    let V:=CounterCode.Stmt.Emitter.extend v j.val
    have prod:=slope_value N.up start.up (last k) V mem bound q j (by simpa only [V,Term.lifted] using record)
      (by simpa only [V,Term.lifted] using dim) (last_value ..)
    simpa only [V,Term.lifted,last_value,hi,f] using lift_lt (last k) i.up _ _ prod (fixed_yields false V mem bound))
  have eq:=binary_results (fun x y=>x && !y) _ _ (slope_value N start i v mem bound q I record dim hi) earlier_
  refine ⟨eq.1,eq.2.trans ?_⟩;apply Bool.eq_iff_iff.mpr
  simp [f,least_linear,Tape.bit,not_and]
  intro _;constructor
  · intro all_ j hj
    exact (field_zero_or_one _).resolve_right (all_ j hj)
  · intro all_ j hj
    rw [all_ j hj];decide

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.linear_value

