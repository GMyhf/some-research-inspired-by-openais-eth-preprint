import Paper7.NativeBarrierCarryMatrix
import Paper7.NativeJetExpression

namespace Paper7.NativeBarrierCarry
open PermissionWordExpression NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial Matrix
abbrev Cell:=Register⊕((Bool×Bool)⊕Unit)
def s (c b:Bool):E Cell:=.input (.inl (c,b))
def w (x y:Bool):E Cell:=.input (.inr (.inl (x,y)))
def p:E Cell:=.input (.inr (.inr ()))
def plus (a b:E Cell):E Cell:=.gate .add a b
def times (a b:E Cell):E Cell:=.gate .mul a b
def low:E Cell:=plus (plus (w false false) (w false true)) (w true false)
def high:E Cell:=plus (plus (w false true) (w true false)) (w true true)
def expression: Register→E Cell
  | (false,false)=>plus (times (s false false) low) (times (s true false) (w false false))
  | (true,false)=>plus (times (s false false) (w true true)) (times (s true false) high)
  | (false,true)=>
    plus (plus (times (s false true) low)
      (times (times p (s false false)) (plus (w false true) (w true false))))
      (plus (times (s true true) (w false false)) (times (times p (s true false)) (w false false)))
  | (true,true)=>plus (plus (times (s false true) (w true true)) (times (s true true) high))
      (times (times p (s true false)) (w true true))
def inputs {R:Type} (power:R) (weight:Bool×Bool→R) (state:State R):Cell→R:=
  Sum.elim state (Sum.elim weight (fun _=>power))

theorem expression_value {R:Type} [CommRing R] (power:R) (weight:Bool×Bool→R) (state:State R) (out:Register):
    (expression out).eval (inputs power weight state)=(matrix power weight *ᵥ state) out:=by
  rcases out with ⟨c,b⟩
  cases c <;> cases b <;>
    simp [expression,inputs,s,w,p,low,high,plus,times,E.eval,PermissionWordExpression.Op.eval,
      Matrix.mulVec,dotProduct,matrix,Fintype.sum_prod_type,Fintype.univ_bool,next,digit]
  all_goals ring

theorem physical_step (out:Register) (width ell e tableAt base:Term k) (key:Cell→Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (power:AlgebraWord f (width.eval v) (ell.eval v))
    (weight:Bool×Bool→AlgebraWord f (width.eval v) (ell.eval v))
    (state:State (AlgebraWord f (width.eval v) (ell.eval v)))
    (fit:∀i,(key i).eval v+NativeJetStore.size (width.eval v) (ell.eval v) (n+1)≤base.eval v)
    (tablefit:tableAt.eval v+width.eval v*((n+1)*(n+1)*(n+1))≤base.eval v)
    (data_:∀i,rep f hm degree m ((key i).eval v) (inputs power weight state i))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (width.eval v))):
    let B:=NativeJetExpression.build width ell e tableAt key (expression out) base
    let result:=rows 0 m (B.code.rows v)
    (∀j:ℕ,j < base.eval v → result j=m j) ∧
      rep f hm degree result (B.address.eval v) ((matrix power weight *ᵥ state) out):=by
  have h:=NativeJetExpression.computed (expression out) width ell e tableAt key base v f hm degree ed m
    (inputs power weight state) fit tablefit data_ tc
  rw [expression_value] at h
  exact h

end Paper7.NativeBarrierCarry
#print axioms Paper7.NativeBarrierCarry.expression_value
#print axioms Paper7.NativeBarrierCarry.physical_step
