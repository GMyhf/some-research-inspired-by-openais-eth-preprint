import Paper7.AlgebraPermissionTransferFourConst
import Paper7.AlgebraPermissionTransferFourPower

/-! The sampler manufactures its three transfer factors and initial
matrix from one on the working tape before the public power loops. -/
namespace Paper7.PermissionTransferFactorBank
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle PermissionTransferCompute PermissionTransferFourRows PermissionTransferFourPower

def which (i:ℕ):Four:=if i=0 then factor 0 else if i=1 then factor 1 else if i=2 then factor 2 else start
def code_ (w one d n:ℕ):List Row:=(List.range n).flatMap fun i=>PermissionTransferFourConst.code_ (which i) w one (atSlot w d i)
def chooseT (w one d i:Term u):Family u:=
  let put (x:Four):=PermissionTransferFourConst.emit x w one (slotT w d i)
  .branch i (.constant 0) (put (factor 0)) (.branch i (.constant 1) (put (factor 1))
    (.branch i (.constant 2) (put (factor 2)) (put start)))
def emit (w one d n:Term u):Family u:=.each n (chooseT w.up one.up d.up (.var (Fin.last u)))

theorem chose (w one d i:Term u) (p:Fin u→ℕ):(chooseT w one d i).rows p=
    PermissionTransferFourConst.code_ (which (i.eval p)) (w.eval p) (one.eval p) (atSlot (w.eval p) (d.eval p) (i.eval p)):=by
  simp only [chooseT,Family.rows,PermissionTransferFourConst.printed,slotT,Term.plus,Term.times_value,Term.eval,Bin.eval,which,atSlot]
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

theorem printed (w one d n:Term u) (p:Fin u→ℕ):(emit w one d n).rows p=code_ (w.eval p) (one.eval p) (d.eval p) (n.eval p):=by
  simp only [emit,Family.rows,chose,Term.lifted,Term.eval,extend,Fin.lastCases_last,code_]

theorem value (w one d n:ℕ) (m:ℤ→Bool) (fit:one+w≤d) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (code_ w one d n)
    (∀j:ℕ,j<d → R j=m j) ∧ ∀i,i<n → Holds w (atSlot w d i) R (which i):=by
  induction n with
  | zero=>simp [code_,rows]
  | succ n ih=>
    let old:=rows 0 m (code_ w one d n);let pos:=atSlot w d n
    have room:d≤pos:=Nat.le_add_right ..
    obtain ⟨keep,ok⟩:=PermissionTransferFourConst.value (which n) w one pos old (fit.trans room)
      ((below_view m old d one w ih.1 fit).trans unit_)
    have eq:code_ w one d (n+1)=code_ w one d n++PermissionTransferFourConst.code_ (which n) w one pos:=by simp [code_,List.range_succ,pos]
    rw [eq,rows_append]
    refine ⟨fun j hj=>(keep j (hj.trans_le room)).trans (ih.1 j hj),?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · have bound:atSlot w d i+w*4≤pos:=by
        rw [next_];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ lt) _
      exact PermissionGaussianRectangle.keep bound _ _ _ keep (ih.2 i lt)
    · exact ok

#print axioms printed
#print axioms value
end Paper7.PermissionTransferFactorBank
