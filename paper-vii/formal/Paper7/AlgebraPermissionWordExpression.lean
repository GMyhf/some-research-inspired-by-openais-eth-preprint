import Paper7.NativeBinaryArithmeticCall
import Paper7.NativeBinaryCopy

/-! Execute a fixed arithmetic expression on words read from actual
RAM windows. The complete modular add, subtract and multiply circuits
preserve their original operands and have explicit output addresses. -/
namespace Paper7.PermissionWordExpression
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
inductive Op | add | sub | mul
inductive E (I:Type)
 | input (i:I)
 | gate (op:Op) (a b:E I)
def Op.eval {R:Type} [Ring R]:Op→R→R→R
  | .add,x,y=>x+y | .sub,x,y=>x-y | .mul,x,y=>x*y
def E.eval {R:Type} [Ring R] (x:I→R):E I→R
  | .input i=>x i
  | .gate op a b=>op.eval (a.eval x) (b.eval x)
structure Block (k:ℕ) where
  code:Family k
  address:Term k
  stop:Term k
def Op.address (w d:Term k):Op→Term k
  | .add=>d | .sub=>d.plus ((Term.constant 2).times w) | .mul=>productTerm w d

def E.build (w:Term k) (key:I→Term k):E I→Term k→Block k
  | .input i,b=>⟨copyTemplate w (key i) b,b,b.plus w⟩
  | .gate op x y,b=>
    let l:=x.build w key b;let r:=y.build w key l.stop;let s:=arithmeticEndTerm w r.stop
    ⟨.seq (.seq l.code r.code) (arithmeticTemplate w l.address r.address r.stop s),op.address w r.stop,s⟩

theorem op_range (op:Op) (w b:Term k) (v:Fin k→ℕ):
    b.eval v≤(op.address w b).eval v ∧ (op.address w b).eval v+w.eval v≤(arithmeticEndTerm w b).eval v:=by
  cases op <;> simp only [Op.address,arithmetic_end_term,product_term,Term.plus,Term.times_value,Term.eval,Bin.eval,
    arithmeticEnd,productAt,acc] <;> omega

theorem ordered (e:E I) (w:Term k) (key:I→Term k) (base:Term k) (v:Fin k→ℕ):
    let B:=e.build w key base
    base.eval v≤B.address.eval v ∧ B.address.eval v+w.eval v≤B.stop.eval v:=by
  induction e generalizing base with
  | input i=>exact ⟨le_rfl,le_rfl⟩
  | gate op x y hx hy=>
    let l:=x.build w key base;let r:=y.build w key l.stop
    have a:=hx base;have b:=hy l.stop;have c:=op_range op w r.stop v
    change base.eval v≤l.address.eval v ∧ l.address.eval v+w.eval v≤l.stop.eval v at a
    change l.stop.eval v≤r.address.eval v ∧ r.address.eval v+w.eval v≤r.stop.eval v at b
    exact ⟨(show base.eval v≤r.stop.eval v by omega).trans c.1,c.2⟩

theorem computed (e:E I) (w:Term k) (key:I→Term k) (base:Term k) (v:Fin k→ℕ)
    (m:ℤ→Bool) (x:I→Word (w.eval v))
    (fit:∀i,(key i).eval v+w.eval v≤base.eval v)
    (data_:∀i,view m ((key i).eval v) (w.eval v)=encode (w.eval v) (x i)):
    let B:=e.build w key base
    let t:=rows 0 m (B.code.rows v)
    (∀i:ℕ,i<base.eval v→t i=m i) ∧ view t (B.address.eval v) (w.eval v)=encode (w.eval v) (e.eval x):=by
  induction e generalizing base m with
  | input i=>
    simp only [E.build,copy_template,E.eval]
    exact ⟨fun j hj=>copy_other _ _ _ _ _ (.inl hj),(copy_value _ _ _ _ (.inl (fit i))).trans (data_ i)⟩
  | gate op f g hf hg=>
    let l:=f.build w key base;let r:=g.build w key l.stop;let W:=w.eval v;let b:=base.eval v
    let t:=rows 0 m (l.code.rows v);let u:=rows 0 t (r.code.rows v)
    have left:=hf base m fit data_
    have la:=ordered f w key base v;have ra:=ordered g w key l.stop v
    change b≤l.address.eval v ∧ l.address.eval v+W≤l.stop.eval v at la
    change l.stop.eval v≤r.address.eval v ∧ r.address.eval v+W≤r.stop.eval v at ra
    have edge:b≤l.stop.eval v:=by omega
    have right:=hg l.stop t (fun i=>(fit i).trans edge) (fun i=>(below_view m t b _ W left.1 (fit i)).trans (data_ i))
    have ord:l.address.eval v+W≤r.stop.eval v:=la.2.trans (by omega)
    have lv: view u (l.address.eval v) W=encode W (f.eval x):=(below_view t u (l.stop.eval v) _ W right.1 la.2).trans left.2
    have ans:=arithmetic_value W (l.address.eval v) (r.address.eval v) (r.stop.eval v) (arithmeticEnd W (r.stop.eval v))
      u (f.eval x) (g.eval x) ord ra.2 le_rfl lv right.2
    have low:=arithmetic_old W (l.address.eval v) (r.address.eval v) (r.stop.eval v) (arithmeticEnd W (r.stop.eval v))
      u ord ra.2 le_rfl
    simp only [E.build,Family.rows,rows_append,arithmetic_template,arithmetic_end_term]
    refine ⟨fun j hj=>(low j (by change j<b at hj;omega)).trans ((right.1 j (hj.trans_le edge)).trans (left.1 j hj)),?_⟩
    cases op with
    | add=>exact ans.1
    | sub=>simpa only [Op.address,Term.plus,Term.times_value,Term.eval,Bin.eval] using ans.2.1
    | mul=>rw [Op.address,product_term];exact ans.2.2

#print axioms computed
end Paper7.PermissionWordExpression
