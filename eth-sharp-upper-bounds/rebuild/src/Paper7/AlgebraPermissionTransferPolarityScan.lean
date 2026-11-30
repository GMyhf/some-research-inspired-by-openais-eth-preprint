import Paper7.AlgebraPermissionTransferOddInverse
import Paper7.NativeBinaryMux

/-! Each actual pin-polarity bit selects an inverse factor on the
tape. The multiplication advances a shared accumulator starting from
the returned word, without receiving either polarity count. -/
namespace Paper7.PermissionTransferPolarityScan
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def stride (p:ℕ):=4*p+3*p*p
def slot (p a i:ℕ):=a+stride p*i
def slotT (p a i:Term u):=a.plus ((((Term.constant 4).times p).plus (((Term.constant 3).times p).times p)).times i)
def step (p neg inv flag a:ℕ):List Row:=muxRows p neg inv flag (a+p)++
  mulRows p p a (a+p+2*p) (a+4*p) (acc (a+4*p) p p+p)
def stepT (p neg inv flag a:Term u):Family u:=let t:=a.plus p;let b:=a.plus ((Term.constant 4).times p)
  .seq (muxTemplate p neg inv flag t) (mulTemplate p p a (t.plus ((Term.constant 2).times p)) b ((accTerm b p p).plus p))
def code_ (p neg inv flags a n:ℕ):List Row:=(List.range n).flatMap (fun i=>step p neg inv (flags+i) (slot p a i))
def emit (p neg inv flags a n:Term u):Family u:=let i:Term (u+1):=.var (Fin.last u)
  .each n (stepT p.up neg.up inv.up (flags.up.plus i) (slotT p.up a.up i))

theorem printed (p neg inv flags a n:Term u) (v:Fin u→ℕ):(emit p neg inv flags a n).rows v=
    code_ (p.eval v) (neg.eval v) (inv.eval v) (flags.eval v) (a.eval v) (n.eval v):=by
  simp only [emit,Family.rows,stepT,mux_template,mul_template,acc_term,slotT,Term.plus,Term.times_value,
    Term.lifted,Term.eval,Bin.eval,extend,Fin.lastCases_last,code_,step,slot,stride]

theorem after (p a n:ℕ):acc (slot p a n+4*p) p p=slot p a (n+1):=by unfold slot stride acc;ring

theorem step_value (p neg inv flag a:ℕ) (m:ℤ→Bool) (x u v:Word p)
    (nf:neg+p≤a) (vf:inv+p≤a) (bf:flag<a) (nu:view m neg p=encode p u) (iv:view m inv p=encode p v) (src:view m a p=encode p x):
    let R:=rows 0 m (step p neg inv flag a)
    (∀i:ℕ,i<a+p → R i=m i) ∧ view R (acc (a+4*p) p p) p=encode p (x*(if m flag then u else v)):=by
  let t:=rows 0 m (muxRows p neg inv flag (a+p))
  have old (i:ℕ) (hi:i<a+p):t i=m i:=mux_old _ _ _ _ _ _ i hi
  have muxv:view t (a+p+2*p) p=encode p (if m flag then u else v):=by
    rw [show view t (a+p+2*p) p=_ from mux_value p neg inv flag (a+p) m (by omega) (by omega) (by omega)]
    rw [nu,iv];cases m flag <;> rfl
  let b:=a+4*p;let s:=acc b p p+p
  have sb:acc b p p+p≤s:=le_rfl
  rw [step,rows_append]
  exact ⟨fun i hi=>(mul_old p p a (a+p+2*p) b s t (by dsimp [b];omega) (by dsimp [b];omega) sb i (by dsimp [b];omega)).trans (old i hi),
    word_mul p a (a+p+2*p) b s t x _ (by dsimp [b];omega) (by dsimp [b];omega) sb
      ((below_view m t (a+p) a p old le_rfl).trans src) muxv⟩

def fold (x u v:Word p) (flags:ℕ→Bool):ℕ→Word p
  | 0=>x
  | n+1=>fold x u v flags n*(if flags n then u else v)

theorem value (p neg inv flags a n:ℕ) (m:ℤ→Bool) (x u v:Word p)
    (nf:neg+p≤a) (vf:inv+p≤a) (bf:flags+n≤a)
    (nu:view m neg p=encode p u) (iv:view m inv p=encode p v) (src:view m a p=encode p x):
    let R:=rows 0 m (code_ p neg inv flags a n)
    (∀i:ℕ,i<a+p → R i=m i) ∧ view R (slot p a n) p=encode p (fold x u v (fun i=>m (flags+i)) n):=by
  induction n with
  | zero=>simpa [code_,rows,slot,fold] using src
  | succ n ih=>
    let t:=rows 0 m (code_ p neg inv flags a n);let s:=slot p a n
    obtain ⟨low,val⟩:=ih (by omega);have as_:a≤s:=Nat.le_add_right ..
    have keep (i:ℕ) (hi:i<a+p):t i=m i:=low i hi
    have b':flags+n<a+p:=by omega
    obtain ⟨old,result⟩:=step_value p neg inv (flags+n) s t _ u v (nf.trans as_) (vf.trans as_) (by omega)
      ((below_view m t (a+p) neg p keep (by omega)).trans nu) ((below_view m t (a+p) inv p keep (by omega)).trans iv) val
    have seq:code_ p neg inv flags a (n+1)=code_ p neg inv flags a n++step p neg inv (flags+n) s:=by simp [code_,List.range_succ,s]
    rw [seq,rows_append]
    refine ⟨fun i hi=>(old i (by change i<a+p at hi;omega)).trans (low i hi),?_⟩
    rw [←after,fold];rw [keep _ b',Nat.cast_add] at result;exact result

#print axioms printed
#print axioms value
end Paper7.PermissionTransferPolarityScan
