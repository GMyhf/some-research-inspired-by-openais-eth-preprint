import Paper7.GlobalTaylorCircuit
import Paper7.GlobalTaylorScalarBits

/-! A sequential forward row has one ordinary expression per homogeneous
degree. Its references to the row being built are always strictly earlier.
This gives finite wiring to the inverse bank without expanding shared nodes. -/
noncomputable section
namespace Paper7.GlobalTaylor.Printed
open TreeDescent SharedCircuit Directional CircuitRows HomogeneousCompilation
open scoped BigOperators
variable {I:Type}

abbrev Addr (I:Type) (n d:ℕ):=Bank I n d⊕Fin (d+1)
def lifted {n d:ℕ} (w:TreeDescent.Wire ℚ (Bank I n d)):TreeDescent.Wire ℚ (Addr I n d):=w.map Sum.inl id
def arg {n d:ℕ} (a:GlobalTaylor.Wire I n) (k:Fin (d+1)):Expr ℚ (Addr I n d):=.atom (lifted (CircuitRows.read a k))
def row {n:ℕ} (d:ℕ) (v:Fin n→ℚ) (g:Gate I n) (k:Fin (d+1)):Expr ℚ (Addr I n d):=match g with
  | .add a b=>.binary .add (arg a k) (arg b k)
  | .sub a b=>.binary .add (arg a k) (.binary .mul (.atom (.inr (-1))) (arg b k))
  | .mul a b=>sumExpr (k.val+1) (fun j=>.binary .mul (arg a (convolutionLeft k j)) (arg b (convolutionRight k j)))
  | .inv a=>let z:=(a.value 0 v)⁻¹
            if k.val=0 then .atom (.inr z) else .binary .mul (.atom (.inr (-z)))
              (sumExpr k.val (fun j=>.binary .mul (arg a ⟨j.val+1,by omega⟩) (.atom (.inl (.inr ⟨k.val-1-j.val,by omega⟩)))))

theorem row_ops {n:ℕ} (d:ℕ) (v:Fin n→ℚ) (g:Gate I n) (k:Fin (d+1)):(row d v g k).ops≤2*(d+1)+1:=by
  cases g with
  | add a b|sub a b|mul a b=>simp [row,arg,Expr.ops,sumExpr_ops] <;>omega
  | inv a=>by_cases h:k.val=0
           · simp only [row,if_pos h,Expr.ops];omega
           · simp only [row,if_neg h,Expr.ops,sumExpr_ops,arg];simp;omega

theorem arg_value {n d:ℕ} (v:Bank I n d→ℚ) (c:Fin (d+1)→ℚ) (a:GlobalTaylor.Wire I n) (k:Fin (d+1)):
    (arg a k).value (Sum.elim v c)=(CircuitRows.read a k).eval v:=by
  unfold arg;cases CircuitRows.read a k <;>rfl

theorem row_value {n:ℕ} (p:Program (Gate I) n) (g:Gate I n) (good:legal 0 (p.push g)) (d:ℕ) (x:I→ℚ)
    (k:Fin (d+1)) (previous:Fin (d+1)→ℚ)
    (old:∀j:Fin (d+1),j.val<k.val→previous j=(series x (gateJet d (jet d p) g)).coeff j.val):
    (row d (GlobalTaylor.run 0 p) g k).value (Sum.elim (state x (jet d p)) previous)=(series x (gateJet d (jet d p) g)).coeff k.val:=by
  have law:=gate_law p g good d x
  cases g with
  | add a b=>rw [show _=(_+_:Polynomial ℚ).coeff k.val from law k.val (by omega),Polynomial.coeff_add]
             simp only [row,Expr.value,Op.eval,arg_value,coeff_read]
  | sub a b=>rw [show _=(_-_:Polynomial ℚ).coeff k.val from law k.val (by omega),Polynomial.coeff_sub]
             change (arg a k).value _+(-1)*(arg b k).value _=_
             rw [arg_value,arg_value,coeff_read,coeff_read];ring
  | mul a b=>
    rw [show _=(_*_:Polynomial ℚ).coeff k.val from law k.val (by omega),InverseBank.convolution]
    simp only [row,sumExpr_value,Expr.value,Op.eval,arg_value,coeff_read,convolutionLeft,convolutionRight]
  | inv a=>
    let j:=wireJet (jet d p) a;let c:=a.value 0 (GlobalTaylor.run 0 p)
    have ord:Order 1 j.tail:=by
      cases a with
      | ref i=>exact (at_radius d p i).order_
      | input i=>intro z hz;obtain rfl:=List.mem_singleton.mp hz;exact le_rfl
      | constant v=>simp [j,wireJet,cJet,Order]
    have eq_:j.origin=c:=by rw [wire_origin,origins]
    have ab:c⁻¹*(series x j).coeff 0=1:=by rw [at_origin x j ord,eq_];exact inv_mul_cancel₀ good.2
    obtain ⟨base,next⟩:=InverseBank.laws _ _ d c⁻¹ ab law
    by_cases zero:k.val=0
    · simpa only [row,if_pos zero,Expr.value,TreeDescent.Wire.eval,Sum.elim_inr,id_eq,zero] using base.symm
    · let m:=k.val-1
      have km:k.val=m+1:=by dsimp [m];omega
      have step:=next m (by omega)
      rw [←km] at step
      rw [step]
      simp only [row,if_neg zero,Expr.value,TreeDescent.Wire.eval,Sum.elim_inr,id_eq,Op.eval,sumExpr_value]
      congr 1
      apply Finset.sum_congr rfl;intro i _
      change (arg a (⟨i.val+1,by omega⟩:Fin (d+1))).value _ * previous ⟨k.val-1-i.val,by omega⟩=_
      rw [arg_value,coeff_read,old _ (by change k.val-1-i.val<k.val;omega)]

/-- Forward substitution writes exactly one new component on each iteration. -/
def fill {n d:ℕ} (z:Fin (d+1)→Expr ℚ (Addr I n d)) (v:Bank I n d→ℚ):(m:ℕ)→m≤d+1→Fin (d+1)→ℚ
  | 0,_=>fun _=>0
  | m+1,h=>
    let old:=fill z v m (by omega)
    Function.update old ⟨m,by omega⟩ ((z ⟨m,by omega⟩).value (Sum.elim v old))

theorem filled {n:ℕ} (p:Program (Gate I) n) (g:Gate I n) (good:legal 0 (p.push g)) (d:ℕ) (x:I→ℚ) (m:ℕ) (hm:m≤d+1):
    ∀k:Fin (d+1),k.val<m→fill (row d (GlobalTaylor.run 0 p) g) (state x (jet d p)) m hm k=(series x (gateJet d (jet d p) g)).coeff k.val:=by
  induction m with
  | zero=>intro k h;omega
  | succ m ih=>
    intro k hk
    by_cases last:k.val=m
    · have eq_:k=(⟨m,by omega⟩:Fin (d+1)):=Fin.ext last
      rw [eq_,fill,Function.update_self];apply row_value p g good
      intro j hj;exact ih (by omega) j hj
    · have ne:k≠(⟨m,by omega⟩:Fin (d+1)):=fun e=>last (congrArg Fin.val e)
      rw [fill,Function.update_of_ne ne];exact ih (by omega) k (by omega)

end Paper7.GlobalTaylor.Printed
#print axioms Paper7.GlobalTaylor.Printed.filled
