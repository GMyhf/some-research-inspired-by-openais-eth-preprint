import Paper7.NormalBarrierQuotientPhysicalDot

/-! Two actual Boolean instructions accumulate each selected entry of
a run-time matrix. All addresses are ordinary counter expressions.
One scratch bit suffices, and the input table survives the whole run. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeAffine
open NativeBinary LowWeight.Physical QuadraticVerifier QuotientRecovery
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def pair_ (a b o s : Term k) : Family (k+1) :=
  .seq (gateTemplate (a.up.plus index) (b.up.plus index) s.up (· && ·)) (gateTemplate o.up s.up o.up Bool.xor)
def row_ (n a b o s : Term k) : Family k := .each n (pair_ a b o s)

theorem cell (a b o s : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (j i : ℕ) (apart : o.eval v≠s.eval v) :
    rows 0 m ((pair_ a b o s).rows (extend v j)) i=
      if i=o.eval v then (m (o.eval v)).xor (m (a.eval v+j:ℕ) && m (b.eval v+j:ℕ))
      else if i=s.eval v then (m (a.eval v+j:ℕ) && m (b.eval v+j:ℕ)) else m i := by
  simp only [pair_,Family.rows,rows_append]
  rw [oneGate]
  simp only [Term.lifted]
  split
  · simp only [oneGate,Term.lifted,if_neg apart]
    simp [Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
  · rw [oneGate]
    simp only [Term.lifted,Term.plus,Term.eval,Bin.eval,index_value]

theorem row_value (n a b o s : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (apart : o.eval v<s.eval v) (la : a.eval v+n.eval v≤o.eval v) (lb : b.eval v+n.eval v≤o.eval v) :
    let out:=rows 0 m ((row_ n a b o s).rows v)
    let f:=fun j:ℕ=>m (a.eval v+j:ℕ) && m (b.eval v+j:ℕ)
    out (o.eval v)=SparseResidual.foldBits f (m (o.eval v)) (n.eval v) ∧
    ∀i:ℕ,i≠o.eval v→i≠s.eval v → out i=m i := by
  let f:=fun j:ℕ=>m (a.eval v+j:ℕ) && m (b.eval v+j:ℕ)
  let P:=fun j (p:ℤ→Bool)=>p (o.eval v)=SparseResidual.foldBits f (m (o.eval v)) j ∧
    ∀i:ℕ,i≠o.eval v→i≠s.eval v→p i=m i
  apply NativeGraphCounter.folded (pair_ a b o s) n v m P ⟨rfl,fun _ _ _=>rfl⟩
  intro j hj p prev
  refine ⟨?_,?_⟩
  · have ax:=prev.2 (a.eval v+j) (by omega) (by omega)
    have bx:=prev.2 (b.eval v+j) (by omega) (by omega)
    rw [cell _ _ _ _ _ _ _ _ apart.ne,if_pos rfl,ax,bx,prev.1]
    rfl
  · intro i io is_
    rw [cell _ _ _ _ _ _ _ _ apart.ne,if_neg io,if_neg is_,prev.2 i io is_]

theorem fold_congr (f g : ℕ→Bool) (z : Bool) (n : ℕ) (h : ∀i<n,f i=g i) :
    SparseResidual.foldBits f z n=SparseResidual.foldBits g z n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [SparseResidual.foldBits,SparseResidual.foldBits,ih (fun i hi=>h i (by omega)),h n (by omega)]

def matrixRow (cols base : Term k) := base.up.plus (index.times cols.up)
def all_ (cnt cols source base dest scratch : Term k) : Family k :=
  .each cnt (row_ cols.up source.up (matrixRow cols base) (dest.up.plus index) scratch.up)

theorem matrix_value (cnt cols source base dest scratch : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (vector_ : source.eval v+cols.eval v≤dest.eval v)
    (matrix_ : base.eval v+cnt.eval v*cols.eval v≤dest.eval v)
    (room : dest.eval v+cnt.eval v≤scratch.eval v) :
    let N:=cnt.eval v
    let B:=cols.eval v
    let A:=source.eval v
    let M:=base.eval v
    let D:=dest.eval v
    let S:=scratch.eval v
    let out:=rows 0 m ((all_ cnt cols source base dest scratch).rows v)
    (∀i<N,out (D+i:ℕ)=SparseResidual.foldBits (fun j:ℕ=>m (A+j:ℕ) && m (M+i*B+j:ℕ)) (m (D+i:ℕ)) B) ∧
    ∀i:ℕ,(i < D ∨ D+N ≤ i)→i≠S → out i=m i := by
  let N:=cnt.eval v
  let B:=cols.eval v
  let A:=source.eval v
  let M:=base.eval v
  let D:=dest.eval v
  let S:=scratch.eval v
  let body:=row_ cols.up source.up (matrixRow cols base) (dest.up.plus index) scratch.up
  let P:=fun n (p:ℤ→Bool)=>(∀i<n,p (D+i:ℕ)=SparseResidual.foldBits
    (fun j:ℕ=>m (A+j:ℕ) && m (M+i*B+j:ℕ)) (m (D+i:ℕ)) B) ∧
    ∀i:ℕ,(i < D ∨ D+n ≤ i)→i≠S→p i=m i
  have init:P 0 m:=⟨by simp,fun _ _ _=>rfl⟩
  apply NativeGraphCounter.folded body cnt v m P init
  intro i hi p prev
  change i<N at hi
  change A+B≤D at vector_
  change M+N*B≤D at matrix_
  change D+N≤S at room
  have rowBound : i*B+B≤N*B:=by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right B hi
  have base_ : (matrixRow cols base).eval (extend v i)=M+i*B := by
    change base.up.eval (extend v i)+(index.times cols.up).eval (extend v i)=_
    rw [Term.times_value,Term.lifted,Term.lifted,index_value]
  have out_ : (dest.up.plus index).eval (extend v i)=D+i := by
    change dest.up.eval (extend v i)+index.eval (extend v i)=_;rw [Term.lifted,index_value]
  have result:=row_value cols.up source.up (matrixRow cols base) (dest.up.plus index) scratch.up (extend v i) p
  simp only [Term.lifted,base_,out_] at result
  change D+i<S → A+B≤D+i → M+i*B+B≤D+i → _ at result
  obtain ⟨hit,rest⟩:=result (by omega) (by omega) (by omega)
  refine ⟨?_,?_⟩
  · intro a ha
    by_cases eq:a=i
    · subst a
      rw [hit,prev.2 (D+i) (Or.inr le_rfl) (by omega)]
      apply fold_congr
      intro j hj
      rw [prev.2 (A+j) (Or.inl (by omega)) (by omega),
        prev.2 (M+i*B+j) (Or.inl (by omega)) (by omega)]
    · exact (rest _ (by omega) (by omega)).trans (prev.1 a (by omega))
  · intro a outside scratch_
    exact (rest a (by omega) scratch_).trans (prev.2 a (by omega) scratch_)

end Paper7.NormalBarrier.SparseWalshCI.TapeAffine
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeAffine.matrix_value

