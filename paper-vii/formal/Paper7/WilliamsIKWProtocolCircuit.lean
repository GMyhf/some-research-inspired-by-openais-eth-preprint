import Paper7.WilliamsIKWProtocolInteger
import Paper7.CircuitEncodingCNF

/-! The integer sum is attached to the parsimonious width-three clauses
of the actual C1 board. Its degree grows linearly in the gate count
even when a gate is shared many times. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck
open CircuitEncoding DefinitionalCNF
def neg (a:Expr):Expr:=.sub (.literal 1) a
def literal {I:Type} (index:I→ℕ) (l:Literal I):Expr:=if l.2 then .slot (index l.1) else neg (.slot (index l.1))
def falsifier {I:Type} (index:I→ℕ):Clause I→Expr
  | []=>.literal 1
  | l::cs=>.mul (neg (literal index l)) (falsifier index cs)
def clauses_ {I:Type} (index:I→ℕ):CNF I→Expr
  | []=>.literal 1
  | c::fs=>.mul (neg (falsifier index c)) (clauses_ index fs)
def ordinal {w g:ℕ}:CircuitEncoding.Wire (Fin w) g→Fin (w+g):=Sum.elim (Fin.castAdd g) (Fin.natAdd w)
def sourceExpr (c:Circuit (Fin w)):=clauses_ (fun i=>(ordinal i).val) (CircuitEncoding.formula c)
def assignment {I:Type} (idx:I→ℕ) (bs:List Bool) (i:I):Bool:=bs[idx i]?.getD false
theorem bit_neg (b:Bool):1-bit b=bit (!b):=by cases b <;>rfl
theorem bit_mul (x y:Bool):bit x*bit y=bit (x&&y):=by cases x <;>cases y <;>rfl
theorem slot (n:ℕ) (bs:List Bool):(bs.map bit)[n]?.getD 0=bit (bs[n]?.getD false):=by rw [List.getElem?_map];cases bs[n]? <;>rfl
theorem lit_eval {I:Type} (idx:I→ℕ) (l:Literal I) (bs:List Bool):
    (literal idx l).at_ (bs.map bit)=bit (literalValue (assignment idx bs) l):=by
  rcases l with ⟨i,b⟩;cases b
  · change 1-(bs.map bit)[idx i]?.getD 0=bit (!(bs[idx i]?.getD false));rw [slot,bit_neg]
  · exact slot (idx i) bs
theorem clause_eval {I:Type} (idx:I→ℕ) (c:Clause I) (bs:List Bool):
    (falsifier idx c).at_ (bs.map bit)=bit (!(clauseValue (assignment idx bs) c)):=by
  induction c with
  | nil=>rfl
  | cons i c ih=>
    rw [falsifier,Expr.at_,ih];change (1-(literal idx i).at_ _)*_=_;rw [lit_eval,bit_neg,bit_mul]
    simp [clauseValue,Bool.not_or]
theorem cnf_eval {I:Type} (idx:I→ℕ) (f:CNF I) (bs:List Bool):
    (clauses_ idx f).at_ (bs.map bit)=bit (f.all (clauseValue (assignment idx bs))):=by
  induction f with
  | nil=>rfl
  | cons c fs ih=>
    rw [clauses_,Expr.at_,ih];change (1-(falsifier idx c).at_ _)*_=_;rw [clause_eval,bit_neg,Bool.not_not,bit_mul];rfl
theorem clause_deg {I:Type} (idx:I→ℕ) (c:Clause I):(falsifier idx c).degree≤c.length:=by
  induction c with
  | nil=>exact le_rfl
  | cons i cs ih=>
    have lit:(literal idx i).degree≤1:=by unfold literal;split <;>exact le_rfl
    change max 0 (literal idx i).degree+(falsifier idx cs).degree≤cs.length+1;omega
theorem cnf_deg {I:Type} (idx:I→ℕ) (f:CNF I) (small:∀d∈f,d.length≤3):(clauses_ idx f).degree≤3*f.length:=by
  induction f with
  | nil=>exact le_rfl
  | cons c fs ih=>
    have one: (falsifier idx c).degree≤3:=(clause_deg ..).trans (small c (List.mem_cons_self ..))
    have last:=ih (fun d h=>small d (List.mem_cons_of_mem _ h))
    change max 0 (falsifier idx c).degree+(clauses_ idx fs).degree≤3*(fs.length+1);omega
theorem source_degree (c:Circuit (Fin w)):(sourceExpr c).degree≤3*(4*c.gates+1):=
  (cnf_deg _ _ (CircuitEncoding.formula_size c).2.2).trans (Nat.mul_le_mul_left _ (CircuitEncoding.formula_size c).2.1)
theorem cube_nonnegative (k:ℕ) (f:List Bool→ℤ) (pos:∀bs,bs.length=k→0≤f bs):0≤cube k f:=by
  induction k generalizing f with
  | zero=>exact pos [] rfl
  | succ k ih=>exact add_nonneg (ih _ (fun bs h=>pos (false::bs) (by simp [h]))) (ih _ (fun bs h=>pos (true::bs) (by simp [h])))
theorem count_zero (k:ℕ) (f:List Bool→ℤ) (pos:∀bs,bs.length=k→0≤f bs):cube k f=0↔∀bs,bs.length=k→f bs=0:=by
  induction k generalizing f with
  | zero=>
    constructor
    · intro eq_ bs h;rw [List.length_eq_zero_iff.mp h];exact eq_
    · intro all_;exact all_ [] rfl
  | succ k ih=>
    let F:=fun b:Bool=>fun bs:List Bool=>f (b::bs)
    have positive (b:Bool) (bs:List Bool) (h:bs.length=k):0≤F b bs:=pos _ (by simp [h])
    have l:=cube_nonnegative k (F false) (positive false);have r:=cube_nonnegative k (F true) (positive true)
    change cube k (F false)+cube k (F true)=0↔_
    constructor
    · intro eq_ bs h;cases bs with
      | nil=>simp at h
      | cons b bs=>cases b <;>exact (ih _ (positive _)).1 (by omega) bs (by simpa using h)
    · intro all_;have h (b:Bool):cube k (F b)=0:=(ih _ (positive b)).2 (fun bs sz=>all_ (b::bs) (by simp [sz]))
      rw [h,h,add_zero]
theorem word_eval (c:Circuit (Fin w)) (bs:List Bool):
    atBits (sourceExpr c) [] bs=bit ((CircuitEncoding.formula c).all (clauseValue (assignment (fun i=>(ordinal i).val) bs))):=cnf_eval _ _ _
theorem row_at (b:Fin w→Bool) (z:Fin g→Bool):
    assignment (fun i=>(@ordinal w g i).val) (List.ofFn (Fin.append b z))=Sum.elim b z:=by
  have get (i:Fin (w+g)):(List.ofFn (Fin.append b z))[i.val]?.getD false=Fin.append b z i:=by
    simp only [List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
  funext i;cases i with
  | inl i=>exact (get (Fin.castAdd g i)).trans (Fin.append_left ..)
  | inr i=>exact (get (Fin.natAdd w i)).trans (Fin.append_right ..)
theorem is_zero (c:Circuit (Fin w)):total (sourceExpr c) [] (w+c.gates)=0↔¬∃b,c.eval b=true:=by
  have pos (bs:List Bool) (_:bs.length=w+c.gates):0≤atBits (sourceExpr c) [] bs:=by rw [word_eval];unfold bit;split <;>decide
  rw [total,count_zero _ _ pos];constructor
  · intro no_ ex;obtain ⟨b,h⟩:=ex
    let z:=c.table.run (Op.value b);let bs:=List.ofFn (Fin.append b z)
    have good:Holds (CircuitEncoding.formula c) (Sum.elim b z):=(CircuitEncoding.satisfies c b z).2 ⟨rfl,h⟩
    have sat:(CircuitEncoding.formula c).all (clauseValue (Sum.elim b z))=true:=List.all_eq_true.mpr good
    have fail:=no_ bs List.length_ofFn;rw [word_eval,row_at,sat] at fail;exact (by decide:bit true≠0) fail
  · intro bad bs _;rw [word_eval];unfold bit
    split
    · next good=>
        let sol:=CircuitEncoding.solutionEquiv c ⟨_,List.all_eq_true.mp good⟩
        exact (bad ⟨sol.val,sol.property⟩).elim
    · rfl
end Paper7.WilliamsIKW.SumCheck
#print axioms Paper7.WilliamsIKW.SumCheck.source_degree
#print axioms Paper7.WilliamsIKW.SumCheck.is_zero
