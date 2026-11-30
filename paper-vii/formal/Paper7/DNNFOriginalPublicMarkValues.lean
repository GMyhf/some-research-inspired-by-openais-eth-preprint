import Paper7.DNNFOriginalPublicMarkKernels

/-! The forward scan's complete vector satisfies its original stepping
rule at every gate. Each gate occupies one satisfiability entry followed
by the reachability columns for all candidate target gates. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer OrdinaryScan

def recursiveFlags (step : (t : Fin g)→(Fin t.val→Bool)→Bool) (t : Fin g):Bool:=
  step t (fun u=>recursiveFlags step (down t u))
termination_by t.val
decreasing_by exact u.isLt

theorem full_flag (step : (t : Fin g)→(Fin t.val→Bool)→Bool) (t : Fin g):
    (scan step g le_rfl).flags[t.val]=recursiveFlags step t:=by
  exact scan_value step (recursiveFlags step) (fun j=>(recursiveFlags.eq_1 ..).symm) g le_rfl t

theorem scan_closed (step : (t : Fin g)→(Fin t.val→Bool)→Bool) (t : Fin g):
    step t (fun u=>(scan step g le_rfl).flags[(down t u).val])=(scan step g le_rfl).flags[t.val]:=by
  simp only [full_flag];exact (recursiveFlags.eq_1 ..).symm

def markValue (D : DAG V g) (i h : ℕ):Bool:=
  if t:i<g then
    if h=0 then (satisfiable D).flags[i] else if u:h-1<g then (reaches D (satisfiable D).flags ⟨h-1,u⟩).flags[i] else false
  else false
theorem sat_value (D : DAG V g) (i : Fin g):markValue D i.val 0=(satisfiable D).flags[i.val]:=by simp only [markValue,dif_pos i.isLt,if_true]
theorem context_value (D : DAG V g) (i u : Fin g):
    markValue D i.val (u.val+1)=(reaches D (satisfiable D).flags u).flags[i.val]:=by simp [markValue,i.isLt,u.isLt]

theorem GateMemory.transfer {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} {e : V≃Fin m} (B:GateMemory (p.values v) e D old)
    (aSmall:addressWidth m<p.bound.eval v) (same:agree ((endGates p).eval v) old mem):GateMemory (p.values v) e D mem:=by
  refine ⟨B.arity,B.gateCount,B.size,?_,?_,B.root⟩
  · intro j hj x hx
    have z:=B.bits j hj x hx
    exact ⟨z.1,(same _ (z.1.trans_le (by rw [upper_eq B];exact Nat.le_add_right ..))).symm.trans z.2⟩
  · intro i q
    have fit:digit q<p.bound.eval v:=by
      cases q with
      | label j=>exact j.isLt.trans aSmall
      | child _ j=>exact j.isLt.trans_le ((addr_linear _).trans (i.isLt.trans B.size).le)
      | _=>exact Nat.zero_lt_of_lt B.size
    have low:=field_inside (p.end_.eval v) g (p.bound.eval v) i.val (Column.ofPin q) (digit q) i.isLt fit
    rw [←upper_eq B] at low;exact (same _ low).symm.trans (B.fields i q)

def stride (p : Ports (Term d)):=(total p).plus (.constant 1)
def markGrid (p : Ports (Term d)):Cuboid.Grid d:=⟨endGates p,total p,stride p,.constant 1⟩
def markEnd (p : Ports (Term d)):=(endGates p).plus ((total p).times (stride p))
def markBody (p : Ports (Term d)) (i h : Term d):Formula d:=
  let b:=endGates p
  let S:=stride p
  .branch h (.constant 0) (satFormula p i b S) (reachFormula p i (h.minus (.constant 1)) b (b.plus h) S)
def fillMark (p : Ports (Term d)):Family d:=
  (Cuboid.table (markGrid p) (markBody p.up.up.up (Cuboid.tick d) (Cuboid.level d))).compile (markEnd p)

theorem stride_value {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem):
    (stride p).eval v=g+1:=by change (total p).eval v+1=_;rw [total_count B]
theorem mark_end {p : Ports (Term d)} {v : Fin d→ℕ} {D : DAG V g} (B:GateMemory (p.values v) e D mem):
    (markEnd p).eval v=(endGates p).eval v+g*(g+1):=by
  simp only [markEnd,Term.plus,Term.eval,Bin.eval,Term.times_value,total_count B,stride_value B]

def markAddr (b g i h : ℕ):=b+i*(g+1)+h
theorem index_mark (b g i h : ℕ):Cuboid.index b (g+1) 1 i h 0=markAddr b g i h:=by simp [markAddr,Cuboid.index]
theorem mark_earlier (b g i h : ℕ) (u : Fin i) (c : ℕ) (small:c<g+1):
    b+c+u.val*(g+1)<markAddr b g i h:=by
  have next:=Nat.mul_le_mul_right (g+1) u.isLt
  rw [Nat.succ_mul] at next;unfold markAddr;omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.scan_closed
