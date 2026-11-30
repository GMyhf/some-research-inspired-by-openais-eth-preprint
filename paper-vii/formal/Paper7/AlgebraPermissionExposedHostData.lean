import Paper7.AlgebraPermissionExposedHostPoint
import Paper7.AlgebraPermissionExposedHostBudget
import Paper7.AlgebraPermissionExposedAnswerPrefix
import Paper7.AlgebraPermissionExposedHeadCopy

/-! The chosen host window may depend on all seven measured dimensions,
including q and R. Its exact genuine bytes are copied to the requested
destination. Neither the address nor the variable output length must
be fixed in advance. -/
namespace Paper7.PermissionExposedHostData
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedTrimmedRecords
  PermissionExposedHostBudget NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open scoped Classical

noncomputable def file {n:ℕ} (F:CNF (Fin n)) (x y z:ℕ) (P:Family 7) (s l:Term 7):List Bool:=
  let G:=formula F x y z;let v:=PermissionBareLayoutContinuation.env G
  view (rows 0 (PermissionBareLayoutFile.bank G) (P.rows v)) (s.eval v) (l.eval v)
def header (P:Family 7) (s n:Term 7):Family 7:=.seq P (PermissionExposedAnswerPrefix.program s n)
def program (P:Family 7) (s n:Term 7) (a:Layout d) (A x y z dst cap:Term d):Family d:=
  let b:=PermissionExposedMeasuredSigned.high cap;let U:=upperT n A
  let top:=(b.plus ((Term.constant 2).times U)).plus (.constant 1)
  .seq (PermissionExposedHostPoint.program (header P s n) (.constant 0) (prefixSize n) a x y z b top)
    (PermissionExposedHeadCopy.program b U dst cap)

theorem written {q:ℕ} (F:CNF (Fin q)) (three:∀C∈F,C.length≤3) (P:Family 7) (s n:Term 7) (a:Layout d)
    (A x y z dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (ready:Ready F a v m) (nv:q≤A.eval v)
    (nr:F.length≤A.eval v) (nh:total F≤A.eval v) (xx:x.eval v≤A.eval v) (yy:y.eval v≤A.eval v) (zz:z.eval v≤A.eval v)
    (early:a.end_.eval v≤dst.eval v) (room:dst.eval v+(file F (x.eval v) (y.eval v) (z.eval v) P s n).length≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (file F (x.eval v) (y.eval v) (z.eval v) P s n) m
      (rows 0 m ((program P s n a A x y z dst cap).rows v)):=by
  let X:=x.eval v;let Y:=y.eval v;let Z:=z.eval v;let G:=formula F X Y Z
  let u:=PermissionBareLayoutContinuation.env G;let dim:=PermissionExposedAutomaticLayout.dim G
  let prev:=rows 0 (PermissionBareLayoutFile.bank G) (P.rows u)
  let fin:=rows 0 prev ((PermissionExposedAnswerPrefix.program s n).rows u)
  let xs:=file F X Y Z P s n;let w:=n.eval u;let K:=(localT n).eval dim
  let b:=PermissionExposedMeasuredSigned.high cap;let U:=upperT n A;let high:=(b.plus ((Term.constant 2).times U)).plus (.constant 1)
  let emit_:=PermissionExposedHostPoint.program (header P s n) (.constant 0) (prefixSize n) a x y z b high
  let M:=rows 0 m (emit_.rows v)
  let prefix_:=PermissionExposedHostSlice.file F X Y Z (header P s n) (.constant 0) (prefixSize n)
  have bv:b.eval v=cap.eval v+1:=rfl
  have bounds:=PermissionExposedHostBudget.bound F (A.eval v) X Y Z n nv nr nh xx yy zz
  have small:w≤K:=bounds.1
  have fits:K≤U.eval v:=by rw [upper_eval];exact bounds.2
  have length_:xs.length=w:=view_length .. 
  have lim:prefix_=view fin 0 (2*K+1):=by
    change view (rows 0 (PermissionBareLayoutFile.bank G) (P.rows u++_)) 0 ((prefixSize n).eval dim)=_
    rw [rows_append,prefix_eval]
  have l:prefix_.length=2*K+1:=by rw [lim,view_length]
  have fee:high.eval v=b.eval v+2*U.eval v+1:=by change b.eval v+((Term.constant 2).times U).eval v+1=_;rw [Term.times_value];rfl
  have copy:=PermissionExposedHostPoint.printed F three (header P s n) (.constant 0) (prefixSize n) a x y z b high v m ready
    (by rw [bv];omega) (by change b.eval v+prefix_.length≤_;rw [l,fee];omega)
  have same (i:ℕ) (hi:i<2*K+1):M (b.eval v+i:ℕ)=fin i:=by
    have window:view M (b.eval v) prefix_.length=prefix_:=copy.1
    rw [l,lim] at window
    rw [view_ofFn,view_ofFn,List.ofFn_inj] at window
    exact (congrFun window ⟨i,hi⟩).trans (by rw [Nat.zero_add])
  obtain ⟨head,actual⟩:=PermissionExposedAnswerPrefix.computed s n u prev
  have prefixHead:PermissionExposedReplySlice.Head M (b.eval v) xs.length:=by
    rw [length_]
    exact ⟨fun i hi=>(same i (by omega)).trans (by simpa only [Nat.zero_add] using head.1 i hi),
      (same w (by omega)).trans (by simpa only [Nat.zero_add] using head.2)⟩
  have data:view M (b.eval v+xs.length+1) xs.length=xs:=by
    rw [length_];apply Eq.trans _ actual
    rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    rw [show b.eval v+w+1+i.val=b.eval v+(w+1+i.val) by omega]
    exact same _ (by have:=i.isLt;omega)
  have emit:=PermissionExposedHeadCopy.written b U dst cap v M xs (length_ ▸ small.trans fits)
    (bv ▸ Nat.lt_succ_self _) room prefixHead data
  have keep:agree (cap.eval v+1) M m:=fun j hj=>copy.2 j (by rw [fee,bv];omega) (.inl (bv ▸ hj))
  rw [program,Family.rows,rows_append]
  exact PermissionExposedMeasuredSigned.prior keep emit

#print axioms written
end Paper7.PermissionExposedHostData
