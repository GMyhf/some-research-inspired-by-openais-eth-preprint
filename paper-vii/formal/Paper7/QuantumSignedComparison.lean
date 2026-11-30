import Paper7.QuantumSurdComparison
import Paper7.AlgebraPermissionGaussianSignedWord
import Paper7.AlgebraPermissionWordExpression

/-! Two real finite-word arithmetic blocks compute the signed square
differences, in opposite orders. Their high bits and the original two
high bits decide the surd comparison without numerical approximation. -/
namespace Paper7.QuantumComparison
open QuantumSurd PermissionWordExpression PermissionDivisionSign FinitePrecision NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
def square (b:Bool):E Bool:=.gate .mul (.input b) (.input b)
def twice:E Bool:=.gate .add (square true) (square true)
def expression (rev:Bool):E Bool:=if rev then .gate .sub twice (square false) else .gate .sub (square false) twice
def delta (x:Pair) (rev:Bool):ℤ:=if rev then 2*x.b^2-x.a^2 else x.a^2-2*x.b^2
def data_ (x:Pair) (b:Bool):ℤ:=if b then x.b else x.a
theorem point (x:Pair) (rev:Bool) (w:ℕ):
    (expression rev).eval (fun b=>(data_ x b:Word w))=((delta x rev:ℤ):Word w):=by
  cases rev <;>simp [expression,square,twice,Op.eval,E.eval,data_,delta] <;>ring
def magnitude (h:ℕ):=2*h+2
theorem bound (x:Pair) (h:ℕ) (oa:x.a.natAbs≤2^h) (ob:x.b.natAbs≤2^h) (rev:Bool):
    (delta x rev).natAbs<2^(magnitude h):=by
  have a: (x.a^2).natAbs≤(2^h)^2:=by rw [Int.natAbs_pow];exact Nat.pow_le_pow_left oa 2
  have b: (2*x.b^2).natAbs≤2*(2^h)^2:=by rw [Int.natAbs_mul,Int.natAbs_pow];exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ob 2)
  have mag:2^(magnitude h)=4*(2^h)^2:=by rw [magnitude,pow_add,Nat.mul_comm 2 h,pow_mul];ring
  have pos:0<(2^h:ℕ)^2:=by positivity
  rw [mag];cases rev
  · exact (Int.natAbs_sub_le ..).trans_lt (by nlinarith [a,b])
  · exact (Int.natAbs_sub_le ..).trans_lt (by nlinarith [a,b])
theorem source_bound (z:ℤ) (h:ℕ) (oz:z.natAbs≤2^h):z.natAbs<2^(magnitude h):=
  oz.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold magnitude;omega))
def flags (a b normal reverse_:Bool):Bool:=if a then if b then false else !reverse_ else if b then !normal else true
theorem exact_ (x:Pair):flags (neg x.a) (neg x.b) (neg (delta x false)) (neg (delta x true))=QuantumSurd.nonneg x:=by
  have signs (z:ℤ):neg z= !(decide (0≤z)):=by
    by_cases h:0≤z
    · simp [neg,h,not_lt.mpr h]
    · simp [neg,h,lt_of_not_ge h]
  have test (u v:ℤ):(!neg (u-v))=decide (v≤u):=by
    by_cases h:v≤u
    · simp [neg,h,not_lt.mpr (sub_nonneg.mpr h)]
    · simp [neg,h,sub_neg.mpr (lt_of_not_ge h)]
  by_cases a:0≤x.a <;>by_cases b:0≤x.b <;>simp [flags,QuantumSurd.nonneg,signs x.a,signs x.b,a,b,delta,test]
def mag (h:Term k):Term k:=((Term.constant 2).times h).plus (.constant 2)
def width (h:Term k):Term k:=(mag h).plus (.constant 1)
theorem mag_ (h:Term k) (v:Fin k→ℕ):(mag h).eval v=magnitude (h.eval v):=rfl
theorem width_ (h:Term k) (v:Fin k→ℕ):(width h).eval v=magnitude (h.eval v)+1:=rfl
def positiveBlock (h:Term k) (key:Bool→Term k) (dst:Term k):Block k:=(expression false).build (width h) key dst
def negativeBlock (h:Term k) (key:Bool→Term k) (dst:Term k):Block k:=(expression true).build (width h) key (positiveBlock h key dst).stop
def program (h:Term k) (key:Bool→Term k) (dst:Term k):Family k:=
  .seq (positiveBlock h key dst).code (negativeBlock h key dst).code
theorem produced (h:Term k) (key:Bool→Term k) (dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:Pair)
    (a_:x.a.natAbs≤2^(h.eval v)) (b_:x.b.natAbs≤2^(h.eval v))
    (fit:∀i,(key i).eval v+(width h).eval v≤dst.eval v)
    (seed:∀i,view m ((key i).eval v) ((width h).eval v)=encode ((width h).eval v) (data_ x i:Word ((width h).eval v))):
    let B:=positiveBlock h key dst;let C:=negativeBlock h key dst
    let z:=rows 0 m ((program h key dst).rows v);let k_:=(mag h).eval v
    (∀i:ℕ,i<dst.eval v→z i=m i) ∧ z (B.address.eval v+k_:ℕ)=neg (delta x false) ∧
      z (C.address.eval v+k_:ℕ)=neg (delta x true):=by
  let B:=positiveBlock h key dst;let C:=negativeBlock h key dst;let W:=(width h).eval v
  let m1:=rows 0 m (B.code.rows v);let z:=rows 0 m1 (C.code.rows v)
  let d:=fun i=>(data_ x i:Word W)
  have one:=computed (expression false) (width h) key dst v m d fit seed
  have bounds:=ordered (expression false) (width h) key dst v
  change dst.eval v≤B.address.eval v ∧ B.address.eval v+W≤B.stop.eval v at bounds
  have later:dst.eval v≤B.stop.eval v:=by omega
  have two:=computed (expression true) (width h) key B.stop v m1 d (fun i=>(fit i).trans later)
    (fun i=>(below_view m m1 _ _ _ one.1 (fit i)).trans (seed i))
  have p:view m1 (B.address.eval v) W=encode W (delta x false:Word W):=one.2.trans (congrArg (encode W) (point x false W))
  have q:view z (C.address.eval v) W=encode W (delta x true:Word W):=two.2.trans (congrArg (encode W) (point x true W))
  have old:=below_view m1 z _ (B.address.eval v) W two.1 bounds.2
  have F:=PermissionGaussianSignedWord.memory_sign (magnitude (h.eval v)) _ z _ (bound x _ a_ b_ false) (old.trans p)
  have G:=PermissionGaussianSignedWord.memory_sign (magnitude (h.eval v)) _ z _ (bound x _ a_ b_ true) q
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(two.1 i (hi.trans_le later)).trans (one.1 i hi),F,G⟩
#print axioms produced
end Paper7.QuantumComparison
