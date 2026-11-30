import Paper7.QuadraticVerifierPhysicalLinear
import Paper7.QuadraticVerifierPhysicalGaussian

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

theorem curved_iff (q : Poly n):curved q=true↔∃c : Col n,mixed q c≠0:=by
  unfold curved;cases h:crossPivot q with
  | none=>simp only [Option.isSome_none,Bool.false_eq_true,false_iff,not_exists,not_not];exact crossPivot_none q h
  | some c=>
    simp only [Option.isSome_some,true_iff]
    exact ⟨c,by rw [crossPivot_some q h];decide⟩

theorem has_linear (q : Poly n):(QuadraticVerifier.pivot (affinePart q)).isSome=true↔∃i : Fin n,(affinePart q).l i≠0:=by
  cases h:QuadraticVerifier.pivot (affinePart q) with
  | none=>simp only [Option.isSome_none,Bool.false_eq_true,false_iff,not_exists,not_not];exact pivot_none h
  | some i=>
    simp only [Option.isSome_some,true_iff]
    exact ⟨i,by rw [pivot_some h];decide⟩

def isCurved (N start : Term k):Formula k:=pairs N (crossing N.up.up start.up.up (last k).up (last (k+1)))
theorem curved_value (N start : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n)
    (record:Stored mem bound (start.eval v) q) (dim:N.eval v=n):
    (isCurved N start).Yields v mem bound (curved q):=by
  have eq:decide (∃c : Col n,Tape.bit (mixed q c)=true)=curved q:=by apply Bool.eq_iff_iff.mpr;simp [nonzero,curved_iff]
  rw [←eq];apply pair_value (dim:=dim)
  intro i j
  let V:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v i.val) j.val
  exact crossing_value _ _ _ _ V mem bound q i j (by simpa only [V,Term.lifted] using record)
    (by simpa only [V,Term.lifted] using dim) (by simp only [V,Term.lifted,last_value]) (last_value ..)

def isLinear (N start : Term k):Formula k:=.any N (slope N.up start.up (last k))
theorem has_value (N start : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n)
    (record:Stored mem bound (start.eval v) q) (dim:N.eval v=n):
    (isLinear N start).Yields v mem bound (QuadraticVerifier.pivot (affinePart q)).isSome:=by
  have eq:decide (∃i : Fin n,Tape.bit ((affinePart q).l i)=true)=(QuadraticVerifier.pivot (affinePart q)).isSome:=by
    apply Bool.eq_iff_iff.mpr;simp [nonzero,has_linear]
  rw [←eq];apply bounded (len:=dim)
  intro i;let V:=CounterCode.Stmt.Emitter.extend v i.val
  exact slope_value _ _ _ V mem bound q i (by simpa only [V,Term.lifted] using record) (by simpa only [V,Term.lifted] using dim) (last_value ..)

def flag (N start : Term k):Formula k:=binary (fun a b=>!a && b) (isCurved N start) (binary Bool.or (isLinear N start) (.bit start))
theorem flag_value (N start : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n)
    (record:Stored mem bound (start.eval v) q) (dim:N.eval v=n):(flag N start).Yields v mem bound (flagged q):=
  binary_results _ _ _ (curved_value N start v mem bound q record dim)
    (binary_results _ _ _ (has_value N start v mem bound q record dim) (read_constant start v mem bound q record))

def rowAt (N bank row : Term k):=bank.plus (row.times (widthT N))
theorem row_value (N bank row : Term k) (v : Fin k→ℕ):(rowAt N bank row).eval v=
    bank.eval v+row.eval v*polyCells (N.eval v):=by simp only [rowAt,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value]

def selectedRow (N S bank row : Term k):Formula k:=
  let early:=Formula.any S (whenLT (last k) row.up (flag N.up (rowAt N.up bank.up (last k))) (.fixed false))
  binary (fun a b=>a && !b) (flag N (rowAt N bank row)) early

def Bank (mem : ℤ→Bool) (dst start : ℕ) (qs : List (Poly n)):Prop:=
  ∀i : Fin qs.length,Stored mem dst (start+i.val*polyCells n) qs[i.val]

theorem selected_value (N S bank row : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (qs : List (Poly n)) (I : Fin qs.length)
    (B:Bank mem bound (bank.eval v) qs) (dim:N.eval v=n) (size:S.eval v=qs.length) (ix:row.eval v=I.val):
    (selectedRow N S bank row).Yields v mem bound (decide (selected qs=some I)):=by
  let pred_:=fun j : Fin qs.length=>if j.val < I.val then flagged qs[j.val] else false
  have earlier_:=bounded S _ v mem bound _ pred_ size (fun j=>by
    let V:=CounterCode.Stmt.Emitter.extend v j.val
    have field:=flag_value N.up (rowAt N.up bank.up (last k)) V mem bound qs[j.val]
      (by simpa only [V,row_value,Term.lifted,last_value,dim] using B j) (by simpa only [V,Term.lifted] using dim)
    simpa only [V,Term.lifted,last_value,ix,pred_] using lift_lt (last k) row.up _ _ field (fixed_yields false V mem bound))
  have one:=flag_value N (rowAt N bank row) v mem bound qs[I.val] (by simpa only [row_value,dim,ix] using B I) dim
  have eq:=binary_results (fun a b=>a && !b) _ _ one earlier_
  refine ⟨eq.1,eq.2.trans ?_⟩;apply Bool.eq_iff_iff.mpr
  simp [pred_,selected_iff,not_and]

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.selected_value

