import Paper7.AlgebraBridgeOrdinaryNodeFacts

/-! Actual fixed-width multiplication of two tagged graph replies.
Unknown stays distinct from zero, and its numerical payload stays zero.
The machine multiplies the actual binary fields, not unary counts. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

def multiply (a b:Option ℕ):Option ℕ:=do
  let x←a
  let y←b
  return x*y

theorem multiply_flag (a b:Option ℕ):(multiply a b).isSome=(a.isSome&&b.isSome):=by
  cases a <;>cases b <;>rfl

theorem multiply_value (a b:Option ℕ):(multiply a b).getD 0=a.getD 0*b.getD 0:=by
  cases a <;>cases b <;>simp [multiply]

structure Replies where
  total:ℕ
  left:Option ℕ
  right:Option ℕ

namespace Replies
def raw (p:Replies):Word:=pair (tally p.total)
  (pair (reply (width p.total) p.left) (reply (width p.total) p.right))

theorem original:Computes raw (fun p=>reply (width p.total) (multiply p.left p.right)):=by
  have src:Computes raw raw:=(copy raw).computes
  have l:Computes raw (fun p=>reply (width p.total) p.left):=src.second.first
  have r:Computes raw (fun p=>reply (width p.total) p.right):=src.second.second
  have lf:=l.then_ (NativeDfsLeaf.MaskFile.takeBit (fun p:Replies=>p.left.isSome)
    (fun p=>NativeBinary.encode (width p.total) ((p.left.getD 0):FinitePrecision.Word (width p.total)))).computes
  have rf:=r.then_ (NativeDfsLeaf.MaskFile.takeBit (fun p:Replies=>p.right.isSome)
    (fun p=>NativeBinary.encode (width p.total) ((p.right.getD 0):FinitePrecision.Word (width p.total)))).computes
  have lv:Words.Out raw (fun p=>width p.total) (fun p=>(p.left.getD 0:ℤ)):=by
    apply (l.then_ (dropOne (fun p:Replies=>p.left.isSome)
      (fun p=>NativeBinary.encode (width p.total) ((p.left.getD 0):FinitePrecision.Word (width p.total)))).computes).congr
    intro p;simp only [Int.cast_natCast]
  have rv:Words.Out raw (fun p=>width p.total) (fun p=>(p.right.getD 0:ℤ)):=by
    apply (r.then_ (dropOne (fun p:Replies=>p.right.isSome)
      (fun p=>NativeBinary.encode (width p.total) ((p.right.getD 0):FinitePrecision.Word (width p.total)))).computes).congr
    intro p;simp only [Int.cast_natCast]
  have flag:=and_ lf rf
  have number:=Words.arithmetic raw (fun p=>width p.total) (fun p=>(p.left.getD 0:ℤ))
    (fun p=>(p.right.getD 0:ℤ)) .mul lv rv
  apply (flag.append number).congr
  intro p
  simp only [reply,multiply_flag,multiply_value,Words.operation,Int.cast_mul,
    Int.cast_natCast,Nat.cast_mul,List.cons_append,List.nil_append]

end Replies
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Replies.original
