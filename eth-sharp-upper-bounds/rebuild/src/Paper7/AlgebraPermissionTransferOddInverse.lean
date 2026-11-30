import Paper7.AlgebraPermissionTransferLiteral
import Paper7.AlgebraPermissionExposedWord

/-! From an actual stored unit, iterating y ← 1−2y in width p for
p rounds produces the modular inverse of 3. All additions and
subtractions read the preceding physical word. -/
namespace Paper7.PermissionTransferOddInverse
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def slot (p a n:ℕ):=a+(3*p)*n
def slotT (p a n:Term u):=a.plus (((Term.constant 3).times p).times n)
def step (p one a:ℕ):=addRows p a a (a+p) (a+4*p) false++subRows p one (a+p) (a+2*p) (a+4*p)
def stepT (p one a:Term u):Family u:=let d:=a.plus p;let s:=a.plus ((Term.constant 4).times p)
  .seq (addTemplate p a a d s false) (subTemplate p one d (a.plus ((Term.constant 2).times p)) s)
def code_ (p one a n:ℕ):List Row:=zeroRows p a++(List.range n).flatMap fun i=>step p one (slot p a i)
def emit (p one a n:Term u):Family u:=let i:Term (u+1):=.var (Fin.last u)
  .seq (zeroTemplate p a) (.each n (stepT p.up one.up (slotT p.up a.up i)))

theorem printed (p one a n:Term u) (v:Fin u→ℕ):(emit p one a n).rows v=code_ (p.eval v) (one.eval v) (a.eval v) (n.eval v):=by
  simp only [emit,Family.rows,zero_template,stepT,add_template,sub_template,slotT,Term.plus,Term.times_value,
    Term.lifted,Term.eval,Bin.eval,extend,Fin.lastCases_last,code_,step,slot]

theorem next_ (p a n:ℕ):slot p a n+3*p=slot p a (n+1):=by unfold slot;ring
def value_ (p:ℕ):ℕ→Word p
  | 0=>0
  | n+1=>1-(value_ p n+value_ p n)

theorem step_value (p one a:ℕ) (m:ℤ→Bool) (x:Word p) (fit:one+p≤a) (o:view m one p=encode p (1:Word p)) (v:view m a p=encode p x):
    let R:=rows 0 m (step p one a)
    (∀t:ℕ,t<a+p → R t=m t) ∧ view R (a+3*p) p=encode p (1-(x+x)):=by
  let b:=rows 0 m (addRows p a a (a+p) (a+4*p) false)
  have old (j:ℕ) (hj:j<a+p):b j=m j:=add_old p a a (a+p) (a+4*p) m false le_rfl le_rfl (by omega) j hj
  have plus:view b (a+p) p=encode p (x+x):=word_add p a a (a+p) (a+4*p) m x x le_rfl le_rfl (by omega) v v
  have minus:=word_sub p one (a+p) (a+2*p) (a+4*p) b 1 (x+x) (by omega) (by omega) (by omega)
    ((below_view m b (a+p) one p old (by omega)).trans o) plus
  rw [step,rows_append]
  exact ⟨fun j hj=>(sub_old p one (a+p) (a+2*p) (a+4*p) b (by omega) (by omega) j (by omega)).trans (old j hj),
    by simpa only [show a+2*p+p=a+3*p by omega] using minus⟩

theorem value (p one a n:ℕ) (m:ℤ→Bool) (fit:one+p≤a) (o:view m one p=encode p (1:Word p)):
    let R:=rows 0 m (code_ p one a n)
    (∀t:ℕ,t<a → R t=m t) ∧ view R (slot p a n) p=encode p (value_ p n):=by
  induction n with
  | zero=>
    simp only [code_,List.range_zero,List.flatMap_nil,List.append_nil,slot,Nat.mul_zero,Nat.add_zero,value_]
    exact ⟨map_old _ _ _ _ _ _ ,by simpa [encode] using zero_value p a m⟩
  | succ n ih=>
    let v:=rows 0 m (code_ p one a n);let pos:=slot p a n
    have low:a≤pos:=Nat.le_add_right ..
    obtain ⟨saved,result⟩:=step_value p one pos v _ (fit.trans low) ((below_view m v a one p ih.1 fit).trans o) ih.2
    have seq:code_ p one a (n+1)=code_ p one a n++step p one pos:=by simp [code_,List.range_succ,pos]
    rw [seq,rows_append]
    exact ⟨fun j hj=>(saved j (by change j<a at hj;omega)).trans (ih.1 j hj),by rw [←next_];exact result⟩

theorem geometric (p n:ℕ):(3:Word p)*value_ p n=1-(-2:Word p)^n:=by
  induction n with
  | zero=>simp [value_]
  | succ n ih=>rw [value_,pow_succ];linear_combination -2*ih

theorem inverse (p:ℕ):value_ p p=((PermissionExposedWord.unit p 0 1)⁻¹:(Word p)ˣ):=by
  let U:=PermissionExposedWord.unit p 0 1
  have three:(U:Word p)=3:=by simp [U,PermissionExposedWord.unit,ZMod.coe_unitOfCoprime]
  have two:(2:Word p)^p=0:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^p)
  have nil:(-2:Word p)^p=0:=by rw [←neg_one_mul (2:Word p),mul_pow,two,mul_zero]
  have val:=geometric p p;rw [nil,sub_zero,←three] at val
  calc
    value_ p p=(↑U⁻¹*(U:Word p))*value_ p p:=by rw [Units.inv_mul,one_mul]
    _=(↑U⁻¹:Word p):=by rw [mul_assoc,val,mul_one]

#print axioms value
#print axioms inverse
end Paper7.PermissionTransferOddInverse
