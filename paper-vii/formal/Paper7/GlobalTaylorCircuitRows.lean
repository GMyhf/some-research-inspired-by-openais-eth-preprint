import Paper7.GlobalTaylorInverseBank

/-! Actual arithmetic circuits for a whole homogeneous register row.
Original inputs and literals are wires. Products use degree convolution
and inverses invoke the triangular sharing bank with the genuine zero-run
inverse. -/
noncomputable section
namespace Paper7.GlobalTaylor.CircuitRows
open TreeDescent SharedCircuit Directional HomogeneousCompilation
open scoped Polynomial BigOperators
variable {I:Type}

abbrev Bank (I:Type) (n d:ℕ):=I⊕(Fin n×Fin (d+1))
def read {n d:ℕ} (w:GlobalTaylor.Wire I n) (k:Fin (d+1)):TreeDescent.Wire ℚ (Bank I n d):=
  match w with
  | .input i=>if k.val=1 then .inl (.inl i) else .inr 0
  | .constant c=>.inr (if k.val=0 then c else 0)
  | .ref j=>.inl (.inr (j,k))

def state {n d:ℕ} (x:I→ℚ) (v:Fin n→Jet I):Bank I n d→ℚ:=
    Sum.elim x (fun jk=>(series x (v jk.1)).coeff jk.2.val)

theorem coeff_read {n d:ℕ} (x:I→ℚ) (v:Fin n→Jet I) (w:GlobalTaylor.Wire I n) (k:Fin (d+1)):
    (read w k).eval (state x v)=(series x (wireJet v w)).coeff k.val:=by
  cases w with
  | ref j=>rfl
  | input i=>
    by_cases h:k.val=1 <;>simp [read,TreeDescent.Wire.eval,state,wireJet,xJet,series,delta,total,wordValue,Polynomial.coeff_C_mul,Polynomial.coeff_X,h,eq_comm]
  | constant c=>
    simp [read,TreeDescent.Wire.eval,state,wireJet,cJet,series,delta,total,Polynomial.coeff_C]

def minus {n d:ℕ} (a b:GlobalTaylor.Wire I n) (k:Fin (d+1)):Expr ℚ (Bank I n d):=
    .binary .add (.atom (read a k)) (.binary .mul (.atom (.inr (-1))) (.atom (read b k)))
def timesRow {n d:ℕ} (a b:GlobalTaylor.Wire I n) (k:Fin (d+1)):Expr ℚ (Bank I n d):=
    sumExpr (k.val+1) (fun j=>.binary .mul (.atom (read a (convolutionLeft k j))) (.atom (read b (convolutionRight k j))))

def make {n:ℕ} (d:ℕ) (v:Fin n→ℚ):Gate I n→Circuit ℚ (Bank I n d) (Fin (d+1))
  | .add a b=>.bundle (fun k=>.gate .add (read a k) (read b k))
  | .sub a b=>.bundle (fun k=>(minus a b k).compile)
  | .mul a b=>.bundle (fun k=>(timesRow a b k).compile)
  | .inv a=>.seq (.wiring (fun k=>read a k)) (InverseBank.out d (a.value 0 v)⁻¹)

theorem make_work {n:ℕ} (d:ℕ) (v:Fin n→ℚ) (g:Gate I n):(make d v g).gates≤2*(d+1)^2:=by
  cases g with
  | add a b=>simp [make,Circuit.gates];nlinarith
  | sub a b=>simp [make,Circuit.gates,minus,Expr.ops];nlinarith
  | mul a b=>
    simp only [make,Circuit.gates,Expr.compile_ops]
    calc _≤∑_k:Fin (d+1),2*(d+1):=by
           apply Finset.sum_le_sum;intro k _;simp [timesRow,sumExpr_ops,Expr.ops];omega
         _=2*(d+1)^2:=by simp;ring
  | inv a=>simp only [make,Circuit.gates,InverseBank.out_work,zero_add];nlinarith

theorem make_value {n:ℕ} (p:Program (Gate I) n) (g:Gate I n) (orig:legal 0 (p.push g))
    (d:ℕ) (x:I→ℚ) (k:Fin (d+1)):
    (make d (run 0 p) g).run (state x (jet d p)) k=(series x (gateJet d (jet d p) g)).coeff k.val:=by
  have law:=gate_law p g orig d x
  cases g with
  | add a b=>
    change _=(series x (gateJet d _ (.add a b))).coeff _
    rw [show _=(_+_:ℚ[X]).coeff k.val from law k.val (by omega),Polynomial.coeff_add]
    exact congrArg₂ (·+·) (coeff_read x (jet d p) a k) (coeff_read x (jet d p) b k)
  | sub a b=>
    rw [show _=(_-_:ℚ[X]).coeff k.val from law k.val (by omega),Polynomial.coeff_sub]
    change (minus a b k).compile.run _ ()=_
    rw [Expr.compile_value];simp only [minus,Expr.value,Op.eval,TreeDescent.Wire.eval,Sum.elim_inr,id_eq]
    change (read a k).eval _+(-1)*(read b k).eval _=_
    rw [coeff_read,coeff_read];ring
  | mul a b=>
    rw [show _=(_*_:ℚ[X]).coeff k.val from law k.val (by omega),InverseBank.convolution]
    change (timesRow a b k).compile.run _ ()=_
    rw [Expr.compile_value,timesRow,sumExpr_value]
    apply Finset.sum_congr rfl;intro j _
    exact congrArg₂ (·*·) (coeff_read x (jet d p) a (convolutionLeft k j)) (coeff_read x (jet d p) b (convolutionRight k j))
  | inv a=>
    let j:=wireJet (jet d p) a;let c:=a.value 0 (run 0 p)
    have ord:Order 1 j.tail:=by
      cases a with
      | ref i=>exact (at_radius d p i).order_
      | input i=>intro a ha;obtain rfl:=List.mem_singleton.mp ha;exact le_rfl
      | constant c=>simp [j,wireJet,cJet,Order]
    have eq_:j.origin=c:=by rw [wire_origin,origins]
    have ab:c⁻¹*(series x j).coeff 0=1:=by rw [at_origin x j ord,eq_];exact inv_mul_cancel₀ orig.2
    change (InverseBank.out d c⁻¹).run (fun l=>(read a l).eval (state x (jet d p))) k=_
    rw [show (fun l:Fin (d+1)=>(read a l).eval (state x (jet d p)))=(fun l=>(series x j).coeff l.val) from funext (coeff_read x (jet d p) a)]
    exact InverseBank.output _ _ d c⁻¹ ab law k

end Paper7.GlobalTaylor.CircuitRows
#print axioms Paper7.GlobalTaylor.CircuitRows.make_work
#print axioms Paper7.GlobalTaylor.CircuitRows.make_value
