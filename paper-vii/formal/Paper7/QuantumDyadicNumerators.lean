import Paper7.QuantumMatrixWordProgram
import Paper7.QuantumDyadicTrial
import Paper7.QuantumSurdSignFile

/-! At one dyadic comparison the coefficient differences have a
linear-in-depth safe magnitude. The actual modular programs multiply
the two input probability pairs by the place value and prefix index.
The j+1 multiplication uses one more addition, including at boundaries. -/
namespace Paper7.QuantumTrialProgram
open QuantumSurd PermissionWordExpression QuantumComparison
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
inductive Source where | parent (b:Bool) | child (b:Bool) | place | digits deriving DecidableEq
def input (p a:Pair) (t j:ℕ):Source→ℤ
  | .parent b=>data_ p b | .child b=>data_ a b | .place=>(2^t:ℕ) | .digits=>j
def result (rev:Bool) (p a:Pair) (t j:ℕ):Pair:=if rev then sub (scale j p) (scale (2^t) a) else sub (scale (2^t) a) (scale (j+1) p)
def expr (rev b:Bool):E Source:=
  let u:E Source:=.gate .mul (.input .place) (.input (.child b))
  let v:E Source:=.gate .mul (.input .digits) (.input (.parent b))
  if rev then .gate .sub v u else .gate .sub u (.gate .add v (.input (.parent b)))
theorem computed (rev b:Bool) (p a:Pair) (t j w:ℕ):
    (expr rev b).eval (fun s=>(input p a t j s:Word w))=(data_ (result rev p a t j) b:Word w):=by
  cases rev <;>cases b <;>simp [expr,E.eval,Op.eval,input,data_,result,sub,scale] <;>ring
def exponent (h t:ℕ):=h+t+1
theorem small (rev b:Bool) (p a:Pair) (t j h:ℕ) (range_:j<2^t)
    (P:∀b,(data_ p b).natAbs≤2^h) (A:∀b,(data_ a b).natAbs≤2^h):
    (data_ (result rev p a t j) b).natAbs≤2^(exponent h t):=by
  have term_ (k:ℕ) (z:ℤ) (k_:k≤2^t) (z_:z.natAbs≤2^h):((k:ℤ)*z).natAbs≤2^(h+t):=by
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add,Nat.mul_comm (2^h)];exact Nat.mul_le_mul k_ z_
  have diff (u v:ℤ) (hu:u.natAbs≤2^(h+t)) (hv:v.natAbs≤2^(h+t)):(u-v).natAbs≤2^(exponent h t):=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add hu hv).trans_eq (by rw [exponent,pow_succ];omega))
  cases rev <;>cases b
  all_goals apply diff <;>apply term_ <;>first | exact le_rfl | exact range_ | exact range_.le | exact P false | exact P true | exact A false | exact A true
def heightT (h t:Term k):Term k:=(h.plus t).plus (.constant 1)
def block (rev:Bool) (h t:Term k) (key:Source→Term k) (dst:Term k):Family k:=
  let w:=width (heightT h t)
  .seq (QuantumMatrixProgram.stored (expr rev false) w key dst)
    (QuantumMatrixProgram.stored (expr rev true) w key (dst.plus w))
def answerKey (h t dst:Term k) (b:Bool):Term k:=if b then dst.plus (width (heightT h t)) else dst
open Interpreter Flat
theorem block_ (rev:Bool) (h t:Term k) (key:Source→Term k) (dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p a:Pair) (j:ℕ)
    (fit:∀i,(key i).eval v+(width (heightT h t)).eval v≤dst.eval v)
    (seed:∀i,view m ((key i).eval v) ((width (heightT h t)).eval v)=encode ((width (heightT h t)).eval v)
      (input p a (t.eval v) j i:Word ((width (heightT h t)).eval v))):
    let w:=(width (heightT h t)).eval v;let out:=rows 0 m ((block rev h t key dst).rows v)
    (∀i:ℕ,i<dst.eval v→ out i=m i) ∧ ∀b,view out ((answerKey h t dst b).eval v) w=
      encode w (data_ (result rev p a (t.eval v) j) b:Word w):=by
  let W:=width (heightT h t);let d:=dst.eval v
  let u:=fun s=>(input p a (t.eval v) j s:Word (W.eval v))
  let first_:=QuantumMatrixProgram.stored (expr rev false) W key dst
  let m1:=rows 0 m (first_.rows v)
  have a0:=QuantumMatrixProgram.stored_ (expr rev false) W key dst v m u fit seed
  have up:dst.eval v≤(dst.plus W).eval v:=Nat.le_add_right _ _
  have a1:=QuantumMatrixProgram.stored_ (expr rev true) W key (dst.plus W) v m1 u (fun i=>(fit i).trans up)
    (fun i=>(below_view m m1 _ _ _ a0.1 (fit i)).trans (seed i))
  simp only [block,Family.rows,rows_append]
  refine ⟨fun i hi=>(a1.1 i (hi.trans_le up)).trans (a0.1 i hi),?_⟩;intro b;cases b
  · exact (below_view m1 _ _ _ _ a1.1 le_rfl).trans (a0.2.trans (congrArg (encode _) (computed ..)))
  · exact a1.2.trans (congrArg (encode _) (computed ..))
#print axioms block_
end Paper7.QuantumTrialProgram
