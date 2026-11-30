import Paper7.AlgebraPermissionGaussianRectangle

/-! One complete materialized Schur array from the current public
matrix shape, including exact signed cell division and writeback.
Neither the numerator nor the previous nonunit pivot is an oracle. -/
set_option maxHeartbeats 1600000
namespace Paper7.PermissionGaussianSchurTable
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle

def numerator (A:ℕ→ℕ→ℤ) (i j:ℕ):ℤ:=A 0 0*A (i+1) (j+1)-A (i+1) 0*A 0 (j+1)
def end_ (k d n:ℕ):=d+(k+1)*(n*n)
def one (k n a previous d i j:ℕ):List Row:=
  let w:=k+1;let source:=addr w a (n+1)
  PermissionGaussianCellExecution.write k (source 0 0) (source (i+1) (j+1)) (source (i+1) 0) (source 0 (j+1))
    previous (addr w d n i j) (end_ k d n)
def code_ (k n a previous d:ℕ):List Row:=schedule n n (one k n a previous d)

def atT (w a n i j:Term u):=a.plus (w.times ((i.times n).plus j))
def endT (k d n:Term u):=d.plus ((k.plus (.constant 1)).times (n.times n))
def cellT (k n a previous d i j:Term u):Family u:=
  let w:=k.plus (.constant 1);let zero:Term u:=.constant 0;let inc (x:Term u):=x.plus (.constant 1)
  let source:=atT w a (inc n)
  PermissionGaussianCellExecution.writer k (source zero zero) (source (inc i) (inc j)) (source (inc i) zero)
    (source zero (inc j)) previous (atT w d n i j) (endT k d n)
def emit (k n a previous d:Term u):Family u:=.each n (.each n.up
  (cellT k.up.up n.up.up a.up.up previous.up.up d.up.up (.var ((Fin.last u).castSucc)) (.var (Fin.last (u+1)))))

theorem printed (k n a previous d:Term u) (v:Fin u→ℕ):(emit k n a previous d).rows v=
    code_ (k.eval v) (n.eval v) (a.eval v) (previous.eval v) (d.eval v):=by
  simp only [emit,Family.rows,cellT,PermissionGaussianCellExecution.printed_write,code_,schedule,
    atT,endT,Term.times_value,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

theorem result (k n a previous d:ℕ) (A:ℕ→ℕ→ℤ) (den:ℤ) (m:ℤ→Bool)
    (fit:a+(k+1)*((n+1)*(n+1))≤d) (pd:previous+(k+1)≤d)
    (src:holds (k+1) a (n+1) (n+1) m (fun i j=>(A i j:Word (k+1))))
    (prev:view m previous (k+1)=encode (k+1) (den:Word (k+1)))
    (nz:den≠0) (dw:den.natAbs<2^k)
    (valid:∀i j,i<n → j<n → den∣numerator A i j ∧ (numerator A i j).natAbs<2^k):
    let ret:=rows 0 m (code_ k n a previous d)
    (∀j:ℕ,j<d → ret j=m j) ∧ holds (k+1) d n n ret (fun i j=>((numerator A i j/den:ℤ):Word (k+1))):=by
  let w:=k+1
  apply PermissionGaussianRectangle.scan
  intro i j hi hj b old
  let destination:=addr w d n i j
  let s:=end_ k d n
  let t:=addr w a (n+1)
  have word (r c:ℕ) (hr:r<n+1) (hc:c<n+1):view b (t r c) w=encode w (A r c:Word w):=
    (below_view m b d _ w old ((bounded hr hc w a).trans fit)).trans (src r c hr hc)
  have off (r c:ℕ) (hr:r<n+1) (hc:c<n+1):t r c+w≤s:=
    ((bounded hr hc w a).trans fit).trans (Nat.le_add_right ..)
  have dep:view b previous w=encode w (den:Word w):=(below_view m b d previous w old pd).trans prev
  have v:=valid i j hi hj
  have pre:=PermissionGaussianCellExecution.value k (t 0 0) (t (i+1) (j+1)) (t (i+1) 0) (t 0 (j+1))
    previous s (A 0 0) (A (i+1) (j+1)) (A (i+1) 0) (A 0 (j+1)) den b
    (off _ _ (by omega) (by omega)) (off _ _ (by omega) (by omega)) (off _ _ (by omega) (by omega))
    (off _ _ (by omega) (by omega)) (pd.trans (Nat.le_add_right ..))
    (word _ _ (by omega) (by omega)) (word _ _ (by omega) (by omega)) (word _ _ (by omega) (by omega))
    (word _ _ (by omega) (by omega)) dep nz v.1 v.2 dw
  have df:destination+w≤s:=bounded hi hj w d
  obtain ⟨keep,ans⟩:=PermissionGaussianCellExecution.store k _ _ _ _ previous destination s b _ df pre
  exact ⟨fun p lo=>keep p ((show p<destination from lo).trans_le ((Nat.le_add_right destination w).trans df)) (.inl lo),ans⟩

#print axioms printed
#print axioms result
end Paper7.PermissionGaussianSchurTable
