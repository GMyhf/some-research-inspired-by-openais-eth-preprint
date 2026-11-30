import Paper7.GlobalTaylorDirectional
import Paper7.HomogeneousCompilation

/-! One reciprocal instruction is expanded by a shared triangular bank.
The previously computed inverse coefficients are wires, so the expression
for degree m+1 contains m+1 products and no recursive expression copies. -/
noncomputable section
namespace Paper7.GlobalTaylor.InverseBank
open Polynomial TreeDescent Directional
open scoped Polynomial BigOperators
abbrev Frame (d m:ℕ):=Fin (d+1)⊕Fin (m+1)

def next (d m:ℕ) (hm:m+1≤d) (b:ℚ):Expr ℚ (Frame d m):=
  .binary .mul (.atom (.inr (-b))) (sumExpr (m+1) (fun j=>
    .binary .mul (.atom (.inl (.inl ⟨j.val+1,by omega⟩))) (.atom (.inl (.inr ⟨m-j.val,by omega⟩)))))

def grow (d m:ℕ) (hm:m+1≤d) (b:ℚ):Circuit ℚ (Frame d m) (Frame d (m+1)):=
  .seq (.par (.wiring (fun i=>.inl i)) (next d m hm b).compile) (.wiring (fun
    | .inl i=>.inl (.inl (.inl i))
    | .inr j=>Fin.lastCases (.inl (.inr ())) (fun i=>.inl (.inl (.inr i))) j))

def build (d:ℕ) (b:ℚ):(m:ℕ)→m≤d→Circuit ℚ (Fin (d+1)) (Frame d m)
  | 0,_=>.wiring (fun | .inl i=>.inl i | .inr _=>.inr b)
  | m+1,hm=>.seq (build d b m (by omega)) (grow d m hm b)

def out (d:ℕ) (b:ℚ):Circuit ℚ (Fin (d+1)) (Fin (d+1)):=.seq (build d b d le_rfl) (.wiring fun i=>.inl (.inr i))

theorem grow_work (d m:ℕ) (hm:m+1≤d) (b:ℚ):(grow d m hm b).gates=2*(m+1)+1:=by
  simp [grow,Circuit.gates,next,Expr.ops,sumExpr_ops];ring

theorem work (d:ℕ) (b:ℚ) (m:ℕ) (hm:m≤d):(build d b m hm).gates=m*(m+2):=by
  induction m with
  | zero=>rfl
  | succ m ih=>change (build d b m _).gates+(grow d m _ b).gates=_;rw [ih,grow_work];ring

theorem out_work (d:ℕ) (b:ℚ):(out d b).gates=d*(d+2):=by change (build d b d _).gates+0=_;rw [work,add_zero]

def row (a y:ℚ[X]) (d m:ℕ):Frame d m→ℚ:=Sum.elim (fun j=>a.coeff j.val) (fun j=>y.coeff j.val)

theorem convolution (a y:ℚ[X]) (n:ℕ):(a*y).coeff n=∑j:Fin (n+1),a.coeff j.val*y.coeff (n-j.val):=by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l=>a.coeff j*y.coeff l)]
  exact (Fin.sum_univ_eq_sum_range (fun z=>a.coeff z*y.coeff (n-z)) (n+1)).symm

theorem laws (a y:ℚ[X]) (d:ℕ) (b:ℚ) (ab:b*a.coeff 0=1) (eq_:EqCut d (a*y) 1):
    y.coeff 0=b ∧ ∀m,m+1≤d→y.coeff (m+1)= -b*∑j:Fin (m+1),a.coeff (j.val+1)*y.coeff (m-j.val):=by
  have base:=eq_ 0 (Nat.zero_le _);simp only [mul_coeff_zero,coeff_one_zero] at base
  refine ⟨?_,?_⟩
  · calc y.coeff 0= (b*a.coeff 0)*y.coeff 0:=by rw [ab,one_mul]
         _=b:=by rw [mul_assoc,base,mul_one]
  · intro m hm;have term:=eq_ _ hm
    rw [convolution,Fin.sum_univ_succ,show (1:ℚ[X]).coeff (m+1)=0 by simp [coeff_one]] at term
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.add_sub_add_right] at term
    calc y.coeff (m+1)=(b*a.coeff 0)*y.coeff (m+1):=by rw [ab,one_mul]
         _=_:=by linear_combination b*term

theorem correct (a y:ℚ[X]) (d:ℕ) (b:ℚ) (ab:b*a.coeff 0=1) (eq_:EqCut d (a*y) 1) (m:ℕ) (hm:m≤d):
    (build d b m hm).run (fun j=>a.coeff j.val)=row a y d m:=by
  obtain ⟨base,step⟩:=laws a y d b ab eq_
  induction m with
  | zero=>
    funext z;rcases z with j|j
    · rfl
    · have e:j.val=0:=by omega
      change b=y.coeff j.val;rw [e,base]
  | succ m ih=>
    change (grow d m hm b).run ((build d b m _).run _)=_
    rw [ih];funext z;rcases z with j|j
    · rfl
    · refine Fin.lastCases ?_ (fun i=>?_) j
      · simp only [grow,Circuit.run,TreeDescent.Wire.eval,Fin.lastCases_last,Sum.elim_inl,Sum.elim_inr,row,Fin.val_last]
        change (next d m hm b).compile.run (row a y d m) ()=y.coeff (m+1)
        rw [Expr.compile_value,step m hm];simp only [next,Expr.value,TreeDescent.Wire.eval,Sum.elim_inr,id_eq,Op.eval,sumExpr_value,Sum.elim_inl,row]
      · simp [grow,Circuit.run,TreeDescent.Wire.eval,row]

theorem output (a y:ℚ[X]) (d:ℕ) (b:ℚ) (ab:b*a.coeff 0=1) (eq_:EqCut d (a*y) 1) (k:Fin (d+1)):
    (out d b).run (fun j=>a.coeff j.val) k=y.coeff k.val:=by
  change (build d b d _).run _ (.inr k)=_;rw [correct a y d b ab eq_ d le_rfl];rfl

end Paper7.GlobalTaylor.InverseBank
#print axioms Paper7.GlobalTaylor.InverseBank.output
#print axioms Paper7.GlobalTaylor.InverseBank.out_work
