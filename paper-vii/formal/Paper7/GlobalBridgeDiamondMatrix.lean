import Paper7.GlobalBridgeDiamonds

/-! The inverse entry, the Schur determinant and the explicit integer
factorization of the rank-h completion use the very same diamond graph. -/
noncomputable section
namespace Paper7.GlobalBridge.Diamonds
open Matrix Finset
open scoped BigOperators Classical

def unitCol {I:Type} [DecidableEq I] (t:I):Matrix I Unit ℤ:=fun v _=>if v=t then 1 else 0
def unitRow {I:Type} [DecidableEq I] (s:I):Matrix Unit I ℤ:=fun _ v=>if v=s then 1 else 0
def cell (x:ℤ):Matrix Unit Unit ℤ:=fun _ _=>x
def col:(r:ℕ)→Matrix (V r) Unit ℤ
  | 0 => fun _ _=>1
  | r+1 => fun i j=>Sum.elim (fun z:Fin 3=>if z=0 then (2:ℤ)^(r+1) else -2^r) (fun z=>col r z j) i
theorem at_start (r:ℕ):(col r) (start r) ()=(2:ℤ)^r:=by cases r <;>simp [col,start]
theorem row_col (r:ℕ):unitRow (start r)*col r=cell (2^r):=by
  ext i j;cases i;cases j;simp [unitRow,Matrix.mul_apply,ite_mul,at_start,cell]

theorem solve (r:ℕ):U r*col r=unitCol (finish r):=by
  induction r with
  | zero=>
    have u0:U 0=1:=by change (1:Matrix (V 0) (V 0) ℤ)+0=1;rw [add_zero]
    rw [u0,Matrix.one_mul];ext i j;cases i;cases j;rfl
  | succ r ih=>
    ext i j;cases j;rw [Matrix.mul_apply,sum_step,U_step]
    cases i with
    | inl i=>
      fin_cases i <;>simp [Fin.sum_univ_three,leaf,fork,next,col,finish,unitCol,ite_mul,at_start,pow_succ]
      ring
    | inr i=>
      change (∑_j:Fin 3,(0:ℤ)*_)+(∑j:V r,U r i j*col r j ())=_
      simp only [zero_mul,sum_const_zero,zero_add]
      have h:=congrFun (congrFun ih i) ();change _=(if (Sum.inr i:Fin 3⊕V r)=.inr (finish r) then 1 else 0)
      simp only [Sum.inr.injEq];exact h

theorem inverse_col (r:ℕ):(U r)⁻¹*unitCol (finish r)=col r:=by
  rw [←solve,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (unitU r),Matrix.one_mul]
theorem inverse_entry (r:ℕ):((U r)⁻¹) (start r) (finish r)=(2:ℤ)^r:=by
  have h:=congrFun (congrFun (inverse_col r) (start r)) ()
  simpa [Matrix.mul_apply,unitCol,mul_ite,at_start] using h

def enlarged (r:ℕ) (t:ℤ):Matrix (V r⊕Unit) (V r⊕Unit) ℤ:=
  Matrix.fromBlocks (U r) (unitCol (finish r)) (unitRow (start r)) (cell t)
abbrev target (r:ℕ):=enlarged r 0
abbrev completion (r:ℕ):=enlarged r ((2:ℤ)^r)

theorem det_enlarged (r:ℕ) (t:ℤ):(enlarged r t).det=t-2^r:=by
  letI:Invertible (U r):=((Matrix.isUnit_iff_isUnit_det _).mpr (unitU r)).invertible
  rw [enlarged,Matrix.det_fromBlocks₁₁,detU,one_mul,Matrix.invOf_eq_nonsing_inv,Matrix.mul_assoc,inverse_col,row_col,Matrix.det_unique]
  rfl
theorem det_target (r:ℕ):(target r).det= -(2:ℤ)^r:=by rw [det_enlarged];simp
theorem entries (r:ℕ) (i j:V r⊕Unit):target r i j=0 ∨ target r i j=1:=by
  cases i with
  | inl i=>cases j with
    | inl j=>exact binaryU r i j
    | inr j=>change unitCol _ i j=0 ∨ _;unfold unitCol;split <;>simp_all [target,enlarged,unitCol]
  | inr i=>cases j with
    | inl j=>change unitRow _ i j=0 ∨ _;unfold unitRow;split <;>simp_all [target,enlarged,unitRow]
    | inr j=>exact Or.inl rfl

def stack {A B C R:Type} (u:Matrix A C R) (v:Matrix B C R):Matrix (A⊕B) C R:=fun i=>Sum.elim u v i
def join {A B C R:Type} (u:Matrix C A R) (v:Matrix C B R):Matrix C (A⊕B) R:=fun i=>Sum.elim (u i) (v i)
theorem four {A B C D E R:Type} [Fintype C] [NonUnitalNonAssocSemiring R]
    (a:Matrix A C R) (b:Matrix B C R) (c:Matrix C D R) (d:Matrix C E R):
    stack a b*join c d=Matrix.fromBlocks (a*c) (a*d) (b*c) (b*d):=by ext i j;cases i <;>cases j <;>rfl
theorem factor (r:ℕ):stack (U r) (unitRow (start r))*join 1 (col r)=completion r:=by
  rw [four,Matrix.mul_one,Matrix.mul_one,solve,row_col];rfl
theorem close (r:ℕ) (i j:V r⊕Unit):((target r i j:ℤ):ZMod (2^r))=(completion r i j:ZMod (2^r)):=by
  cases i with
  | inl i=>cases j <;>rfl
  | inr i=>cases j with
    | inl j=>rfl
    | inr j=>
      change ((0:ℤ):ZMod (2^r))=(((2:ℤ)^r:ℤ):ZMod (2^r))
      rw [Int.cast_zero,Int.cast_pow,Int.cast_ofNat]
      symm;have eq:((2^r:ℕ):ZMod (2^r))=(2:ZMod (2^r))^r:=by push_cast;rfl
      rw [←eq];exact (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
end Paper7.GlobalBridge.Diamonds
#print axioms Paper7.GlobalBridge.Diamonds.inverse_entry
#print axioms Paper7.GlobalBridge.Diamonds.det_target
#print axioms Paper7.GlobalBridge.Diamonds.factor
