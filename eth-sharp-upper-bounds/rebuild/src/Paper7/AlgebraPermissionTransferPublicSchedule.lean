import Paper7.AlgebraPermissionTransferGeneratedTables
import Paper7.AlgebraPermissionTransferOriginalMachine

/-! A single unary occurrence count determines the dimensions,
precision and memory layout. A bounded search on its actual binary
counter selects the unique binomial column count for the producer. -/
namespace Paper7.PermissionTransferPublicSchedule
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionTransferTables PermissionGaussianCapacity PermissionTransferReadBudget PermissionTransferGeneratedTables
  PermissionTransferRankPolynomial

def colsT (h:Term u) (body:Family (u+1)):Family u:=let q:Term (u+1):=.var (Fin.last u)
  .each ((p₃T h).plus (.constant 1)) (.branch ((Term.constant 6).times q) (p₃T h.up) body .empty)
theorem cols (h:Term u) (body:Family (u+1)) (p:Fin u→ℕ):(colsT h body).rows p=body.rows (extend p (ncol (h.eval p))):=by
  let n:=h.eval p;let c:=ncol n
  have eq:6*c=p₃ n:=size n
  have mem:c∈List.range (p₃ n+1):=List.mem_range.mpr (by omega)
  simp only [colsT,Family.rows,p₃T,p₂T,Term.lifted,Term.plus,Term.times_value,Term.eval,Bin.eval,extend,Fin.lastCases_last]
  change (List.range (p₃ n+1)).flatMap (fun j=>if 6*j=p₃ n then body.rows (extend p j) else [])=body.rows (extend p c)
  rw [←PermissionTransferGridSearch.one (List.range (p₃ n+1)) c (fun j=>body.rows (extend p j)) (List.nodup_range) mem]
  apply List.flatMap_congr;intro j _
  by_cases e:j=c
  · rw [if_pos e,if_pos (by omega)]
  · rw [if_neg e,if_neg (by omega)]

def bitsT (h:Term u):=let r:=nrowsT h
  ((r.plus ((Term.constant 2).times (((Term.constant 4).plus ((Term.constant 36).times h)).times h))).plus h).plus (.constant 2)
theorem bits_eval (h:Term u) (p:Fin u→ℕ):(bitsT h).eval p=bits (h.eval p):=by
  simp only [bitsT,size_eval,Term.plus,Term.times_value,Term.eval,Bin.eval,bits,PermissionTransferGramOriginal.budget]

def w_ (h:ℕ):=precision (ncol h) (bits h)+1
def marker (h:ℕ):=w_ h*nrow h
def one_ (h:ℕ):=marker h+1
def matrix_ (h:ℕ):=one_ h+w_ h
def vector_ (h:ℕ):=matrix_ h+w_ h*(nrow h*ncol h)
def work_ (h:ℕ):=vector_ h+w_ h*ncol h
def output (h:ℕ):=PermissionTransferCombined.answer (nrow h) (ncol h) (bits h) (work_ h)

def code_ (h:ℕ):List Row:=let w:=w_ h;let r:=nrow h;let c:=ncol h;let o:=one_ h;let a:=matrix_ h;let v:=vector_ h
  PermissionTransferInput.setup w r 0++matrix h w o a++vector h w o v++PermissionTransferCombined.code_ r c (bits h) a v 0 o (work_ h)
def body (h c:Term u):Family u:=let r:=nrowsT h;let b:=bitsT h;let w:=(PermissionGaussianMachine.precT c b).plus (.constant 1)
  let o:=(w.times r).plus (.constant 1);let a:=o.plus w;let v:=a.plus (w.times (r.times c));let s:=v.plus (w.times c)
  .seq (.seq (.seq (PermissionTransferInput.setupT w r (.constant 0)) (matrixT h w o a c)) (vectorT h w o v c))
    (PermissionTransferCombined.emit r c b a v (.constant 0) o s)
def family:Family 1:=let h:Term 1:=.var 0;colsT h (body h.up (.var (Fin.last 1)))

theorem body_rows (h c:Term u) (p:Fin u→ℕ) (count:c.eval p=ncol (h.eval p)):(body h c).rows p=code_ (h.eval p):=by
  simp only [body,Family.rows,PermissionTransferInput.printed,matrix_printed _ _ _ _ _ _ count,vector_printed _ _ _ _ _ _ count,
    PermissionTransferCombined.printed,PermissionGaussianMachine.precT,Term.plus,Term.times_value,Term.eval,Bin.eval,size_eval,
    bits_eval,count,code_,vector_,matrix_,one_,marker,work_,w_,precision,work,PermissionGaussianPhysicalCells.bits]

theorem printed (p:Fin 1→ℕ):family.rows p=code_ (p 0):=by
  rw [family,cols,body_rows _ _ _ (by simp only [Term.lifted,Term.eval,extend,Fin.lastCases_last])]
  simp only [Term.lifted,Term.eval]

#print axioms cols
#print axioms printed
end Paper7.PermissionTransferPublicSchedule
