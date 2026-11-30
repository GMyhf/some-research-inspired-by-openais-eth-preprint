import Paper7.FinitePrecisionBinaryPanel
import Paper7.FinitePrecisionDenseHermite

/-! A true Boolean circuit for each low coefficient of an integer
polynomial expression. Forking the two previously generated arrays
is charged once at each operation in the input expression. -/

namespace Paper7.BinaryPanel

open WordSimulation HermiteEmitter HermiteEmitter.Expr Polynomial Finset
open scoped BigOperators Polynomial

variable {I:Type} {B J:ℕ}
abbrev PairPort (J B:ℕ):=Port J B⊕Port J B

def state (B:ℕ) (a:Fin J→ℤ) : Port J B→Bool := fun p=>enc B (a p.1) p.2

def indexed (op:RingOp) (i j:Fin J) : Code (PairPort J B) B :=
  op.block (fun v=>.inl (i,v)) (fun v=>.inr (j,v))

theorem indexed_run (op:RingOp) (i j:Fin J) (l r:Fin J→ℤ) :
    (indexed (B:=B) op i j).run (Sum.elim (state B l) (state B r))=enc B (arithmetic op (l i) (r j)) := by
  rw [indexed,RingOp.block_correct]
  change bits (op.eval (bitWord (enc B (l i))) (bitWord (enc B (r j))))=_
  rw [enc,enc,bitWord_bits,bitWord_bits,modular];rfl

def binary (op:RingOp) (J B:ℕ) : Block (PairPort J B) (Port J B) :=
  collect J (fun i=>match op with
    | .add | .sub=>indexed op i i
    | .mul=>accumulate (i.val+1) (fun t=>indexed .mul ⟨t.val,(Nat.le_of_lt_succ t.isLt).trans_lt i.isLt⟩
          ⟨i.val-t.val,(Nat.sub_le ..).trans_lt i.isLt⟩))

noncomputable def binaryPoly (op:RingOp) (P Q:ℤ[X]) := match op with | .add=>P+Q | .sub=>P-Q | .mul=>P*Q

theorem binary_run (op:RingOp) (P Q:ℤ[X]) :
    (binary op J B).run (Sum.elim (state B (fun i=>P.coeff i.val)) (state B (fun i=>Q.coeff i.val)))=
    state B (fun i=>(binaryPoly op P Q).coeff i.val) := by
  funext ⟨i,j⟩
  rw [binary,collect_run]
  cases op with
  | add=>exact congrFun (indexed_run .add i i _ _) j |>.trans (by simp [arithmetic,state,binaryPoly])
  | sub=>exact congrFun (indexed_run .sub i i _ _) j |>.trans (by simp [arithmetic,state,binaryPoly])
  | mul=>
    let f (t:Fin (i.val+1)):Code (PairPort J B) B:=indexed .mul ⟨t.val,(Nat.le_of_lt_succ t.isLt).trans_lt i.isLt⟩
       ⟨i.val-t.val,(Nat.sub_le ..).trans_lt i.isLt⟩
    have e:=sum_run (i.val+1) f (Sum.elim (state B (fun i=>P.coeff i.val)) (state B (fun i=>Q.coeff i.val)))
      (fun t=>P.coeff t.val*Q.coeff (i.val-t.val)) (fun t=>indexed_run .mul _ _ _ _)
    have c : (∑t:Fin (i.val+1),P.coeff t.val*Q.coeff (i.val-t.val))=(P*Q).coeff i.val := by
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v=>P.coeff u*Q.coeff v)]
      exact Fin.sum_univ_eq_sum_range (fun t=>P.coeff t*Q.coeff (i.val-t)) _
    rw [c] at e;exact congrFun e j

def panelBudget (J B:ℕ):=(J+1)^2*(2*gateBudget B+B+1)

theorem binary_cost (op:RingOp) : (binary op J B).gates≤panelBudget J B := by
  rw [binary,collect_cost]
  have each (i:Fin J) : ((match op with
    | .add | .sub=>indexed op i i
    | .mul=>accumulate (i.val+1) (fun t=>indexed .mul ⟨t.val,(Nat.le_of_lt_succ t.isLt).trans_lt i.isLt⟩
      ⟨i.val-t.val,(Nat.sub_le ..).trans_lt i.isLt⟩)):Code (PairPort J B) B).gates≤(J+1)*(2*gateBudget B+B+1) := by
    have hi:i.val+1≤J:=i.isLt
    cases op
    · apply (word_cost .add ..).trans;nlinarith
    · apply (word_cost .sub ..).trans;nlinarith
    · apply (sum_cost ..).trans
      have e:(∑t:Fin (i.val+1),(indexed (B:=B) .mul (⟨t.val,(Nat.le_of_lt_succ t.isLt).trans_lt i.isLt⟩:Fin J)
          ⟨i.val-t.val,(Nat.sub_le ..).trans_lt i.isLt⟩).gates)≤(i.val+1)*gateBudget B:=by
        calc
          _≤∑_t:Fin (i.val+1),gateBudget B:=sum_le_sum (fun _ _=>word_cost .mul ..)
          _=_:=by simp
      nlinarith [Nat.mul_le_mul_right (gateBudget B) hi]
  calc
    _≤∑_i:Fin J,(J+1)*(2*gateBudget B+B+1):=sum_le_sum (fun i _=>each i)
    _≤_:=by simp [panelBudget];nlinarith

def lower (J B:ℕ) : Expr→Block I (Port J B)
  | .value z=>collect J (fun i=>literal B (if i.val=0 then z else 0))
  | .symbol=>collect J (fun i=>literal B (if i.val=1 then 1 else 0))
  | .add p q=>.seq (.fork (lower J B p) (lower J B q)) (binary .add J B)
  | .sub p q=>.seq (.fork (lower J B p) (lower J B q)) (binary .sub J B)
  | .mul p q=>.seq (.fork (lower J B p) (lower J B q)) (binary .mul J B)

theorem lower_run (P:Expr) (x:I→Bool) :
    (lower J B P).run x=state B (fun i=>P.poly.coeff i.val) := by
  induction P with
  | symbol=>funext ⟨i,j⟩;rw [lower,collect_run,literal_run];simp [state,poly,coeff_X,eq_comm]
  | value z=>funext ⟨i,j⟩;rw [lower,collect_run,literal_run];rw [state,poly,coeff_C]
  | add p q ih jh=>simp only [lower,Block.run,ih,jh];exact binary_run .add _ _
  | sub p q ih jh=>simp only [lower,Block.run,ih,jh];exact binary_run .sub _ _
  | mul p q ih jh=>simp only [lower,Block.run,ih,jh];exact binary_run .mul _ _

theorem lower_cost (P:Expr) : (lower (I:=I) J B P).gates≤P.nodes*panelBudget J B := by
  have leaf:J*B≤panelBudget J B:=by unfold panelBudget;ring_nf;omega
  induction P with
  | symbol | value _=>simpa only [lower,collect_cost,literal_cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nodes,one_mul] using leaf
  | add p q ih jh=>simp only [lower,Block.gates,nodes];nlinarith [binary_cost (J:=J) (B:=B) .add]
  | sub p q ih jh=>simp only [lower,Block.gates,nodes];nlinarith [binary_cost (J:=J) (B:=B) .sub]
  | mul p q ih jh=>simp only [lower,Block.gates,nodes];nlinarith [binary_cost (J:=J) (B:=B) .mul]

#print axioms binary_run
#print axioms lower_run
#print axioms lower_cost

end Paper7.BinaryPanel
