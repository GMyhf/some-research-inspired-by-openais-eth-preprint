import Paper7.MainLayoutIntegers
import Paper7.FinitePrecisionIntegerCircuit
import Mathlib.Algebra.BigOperators.Fin

/-! An indexed shared integer graph for the complete alternating replacement row.
Each new walk column and its factorial-weighted sum reuse the previous
column at every exchange location. -/

namespace Paper7.WalkEmitter
open MainLayout TreeDescent
open scoped BigOperators

variable {D Q:ℕ} {A:Type} [LinearOrder A]
abbrev Addr (D:ℕ):=Fin D⊕Fin D

def labels (Q r:ℕ) : Label (Fin Q) (Fin r)≃Fin ((r*r)^Q) :=
  (Equiv.piCongrRight (fun _=>finProdFinEquiv)).trans finFunctionFinEquiv

def weight (j:ℕ) (c:ℕ→ℤ) : ℤ :=
  ∑h∈Finset.range (j+1),(-1:ℤ)^h*(j.factorial/h.factorial:ℕ)*c h

theorem weight_zero (c:ℕ→ℤ) : weight 0 c=c 0 := by simp [weight]

theorem weight_succ (j:ℕ) (c:ℕ→ℤ) :
    weight (j+1) c=(j+1:ℕ)*weight j c+(-1:ℤ)^(j+1)*c (j+1) := by
  rw [weight,Finset.sum_range_succ,weight,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro h hh
    have hd:=Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hh))
    have e:(j+1).factorial/h.factorial=(j+1)*(j.factorial/h.factorial):=by
      rw [Nat.factorial_succ,Nat.mul_div_assoc _ hd]
    rw [e,Nat.cast_mul];ring
  · simp [Nat.factorial_ne_zero]

def read (v:Addr D) : Expr ℤ (Addr D):=.atom (.inl v)
def value (a:ℤ) : Expr ℤ (Addr D):=.atom (.inr a)
def times (a:ℤ) (v:Addr D) : Expr ℤ (Addr D):=.binary .mul (value a) (read v)

variable (e:Label (Fin Q) A≃Fin D)

def next (a:ℕ) (u:Fin D) : Expr ℤ (Addr D) :=
  .binary .add (sumExpr Q (fun t=>.binary .add (read (.inl u))
    (times (-1) (.inl (e (exchange t (e.symm u)))))))
    (times (-2*(a:ℤ)) (.inl u))

omit [LinearOrder A] in
theorem next_run (a:ℕ) (m:Label (Fin Q) A→Label (Fin Q) A→ℤ)
    (y:Label (Fin Q) A) (s:Addr D→ℤ) (hc:∀u,s (.inl u)=m (e.symm u) y) (u:Fin D) :
    (next e a u).value s=increment a m (e.symm u) y := by
  simp only [next,Expr.value,Op.eval,sumExpr_value,read,times,value,Wire.eval,Sum.elim_inl,
    Sum.elim_inr,id_eq,hc,Equiv.symm_apply_apply,neg_one_mul,increment,sub_eq_add_neg]
  ring

omit [LinearOrder A] in
theorem next_cost (a:ℕ) (u:Fin D) : (next e a u).ops=3*Q+2 := by
  simp [next,read,times,value,Expr.ops,sumExpr_ops];omega

def mix (j:ℕ) (u:Fin D) : Expr ℤ (Addr D) :=
  .binary .add (times (j+1:ℕ) (.inr u)) (times ((-1:ℤ)^(j+1)) (.inl u))

def step (lo j:ℕ) : Circuit ℤ (Addr D) (Addr D) :=
  .seq (.par (.bundle (fun u=>(next e (lo+j) u).compile)) (.wiring (fun i=>.inl (.inr i))))
    (.par (.wiring (fun i=>.inl (.inl i))) (.bundle (fun u=>(mix j u).compile)))

def initial (y:Label (Fin Q) A) : Circuit ℤ Unit (Addr D) :=
  .wiring (fun z=>.inr (if e.symm (z.elim id id)=y then 1 else 0))

def columns (lo:ℕ) (y:Label (Fin Q) A) : ℕ→Circuit ℤ Unit (Addr D)
  | 0=>initial e y
  | j+1=>.seq (columns lo y j) (step e lo j)

def observation (lo j:ℕ) (y:Label (Fin Q) A) : Addr D→ℤ :=
  Sum.elim (fun u=>chain lo j (e.symm u) y)
    (fun u=>weight j (fun h=>chain lo h (e.symm u) y))

theorem step_run (lo j:ℕ) (y:Label (Fin Q) A) :
    (step e lo j).run (observation e lo j y)=observation e lo (j+1) y := by
  let m:Addr D→ℤ:=Sum.elim (fun u=>chain lo (j+1) (e.symm u) y)
    (fun u=>weight j (fun h=>chain lo h (e.symm u) y))
  have front:(Circuit.par (.bundle (fun u=>(next e (lo+j) u).compile))
      (.wiring (fun i=>.inl (.inr i))) : Circuit ℤ (Addr D) (Addr D)).run
      (observation e lo j y)=m := by
    funext z;rcases z with u|u
    · change (next e (lo+j) u).compile.run _ ()=_
      rw [Expr.compile_value];exact next_run e _ _ y _ (fun _=>rfl) u
    · rfl
  change (Circuit.par _ _).run ((Circuit.par _ _).run _)=_
  rw [front]
  funext z;rcases z with u|u
  · rfl
  · change (mix j u).compile.run m ()=_
    rw [Expr.compile_value]
    exact (weight_succ j (fun h=>chain lo h (e.symm u) y)).symm

theorem columns_run (lo j:ℕ) (y:Label (Fin Q) A) (x:Unit→ℤ) :
    (columns e lo y j).run x=observation e lo j y := by
  induction j with
  | zero=>
    funext z;rcases z with u|u
    · rfl
    · exact (weight_zero (fun h=>chain lo h (e.symm u) y)).symm
  | succ j ih=>
    change (step e lo j).run ((columns e lo y j).run x)=_
    rw [ih,step_run]

omit [LinearOrder A] in
theorem step_cost (lo j:ℕ) : (step e lo j).gates=D*(3*Q+5) := by
  simp [step,Circuit.gates,Expr.compile_ops,next_cost,mix,times,read,value,Expr.ops];ring

theorem columns_cost (lo j:ℕ) (y:Label (Fin Q) A) :
    (columns e lo y j).gates=j*(D*(3*Q+5)) := by
  induction j with
  | zero=>simp [columns,initial,Circuit.gates]
  | succ j ih=>simp only [columns,Circuit.gates,ih,step_cost,Nat.succ_mul]

def matrix (lo k:ℕ) (u:Label (Fin Q) A) : Circuit ℤ Unit (Fin D) :=
  .bundle (fun y=>.seq (columns e lo (e.symm y) k)
    (.gate .mul (.inr ((-1:ℤ)^lo)) (.inl (.inr (e (full u))))))

theorem matrix_run (lo k:ℕ) (u:Label (Fin Q) A) (x:Unit→ℤ) (y:Fin D) :
    (matrix e lo k u).run x y=intMatrix lo k u (e.symm y) := by
  change (-1:ℤ)^lo*(columns e lo (e.symm y) k).run x (.inr (e (full u)))=_
  rw [columns_run]
  simp only [observation,Sum.elim_inr,Equiv.symm_apply_apply,intMatrix,weight]

theorem matrix_cost (lo k:ℕ) (u:Label (Fin Q) A) :
    (matrix e lo k u).gates=D*(k*(D*(3*Q+5))+1) := by
  simp [matrix,Circuit.gates,columns_cost]

#print axioms matrix_run
#print axioms matrix_cost
end Paper7.WalkEmitter
