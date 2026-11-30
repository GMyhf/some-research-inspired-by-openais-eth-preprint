import Paper7.DegreeThreePlaneAddressProgram
import Paper7.DegreeThreePlaneAddressInitial
import Paper7.DegreeThreePlanePhaseState

/-! The graph's k+1 successive ladder pairs and the printer's groups of
four pairs have the same ordinal at every position, including the last
pair and phases with no crossings. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Address
open PlaneDrawing.Numeric Physical
open scoped Classical
variable {p:Input}
def ladder (p:Input) (i:A p) (d:ℕ):Op:=.link (first p i d) (last_ p i d)
theorem links_eq (p:Input) (i:A p):Phase.linksAt (sizeAt p (rank p i).val)
    (ownerSlot p (rank p i).val (Compiler.owner p i)) (clauseSlot p i) (4*C p i)=
    ((crossings p i).flatMap fun j=>List.ofFn fun r:Fin 4=>ladder p i (4*offset p i j+r.val))++
      [.link (first p i (4*C p i)) (clauseSlot p i)]:=by
  let xs:=crossings p i
  change List.ofFn (fun u:Fin (4*C p i+1)=>ladder p i u.val)=_
  rw [List.ofFn_succ',List.concat_eq_append]
  apply congrArg₂ List.append
  · change List.ofFn (fun u:Fin (4*C p i)=>ladder p i u.val)=_
    rw [←crossing_count,List.ofFn_mul']
    calc
      _=(List.ofFn fun k:Fin xs.length=>List.ofFn fun r:Fin 4=>ladder p i (4*offset p i xs[k.val]+r.val)).flatten:=by
        apply congrArg List.flatten;apply congrArg List.ofFn;funext k
        apply congrArg List.ofFn;funext r;rw [crossing_offset]
      _=_:=by
        change (List.ofFn (fun k:Fin xs.length=>(fun j=>List.ofFn (fun r:Fin 4=>ladder p i (4*offset p i j+r.val))) xs[k.val])).flatten=_
        exact congrArg List.flatten (List.ofFn_getElem_eq_map xs (fun j=>List.ofFn (fun r:Fin 4=>ladder p i (4*offset p i j+r.val))))
  · change [Op.link _ (last_ p i (4*C p i))]=_
    simp [last_]

theorem phase_eq (t:A p) (match_:Fits p t.val (labels p t.val) (old p t.val)):
    Trace.phase (state p (labels p t.val)) (presented p (labels p t.val)) (Occurrence.item p.T (order p t)) (typedCrossings p t)=sourcePhase p (order p t):=by
  let i:=order p t
  let s:=state p (labels p t.val)
  let P:=presented p (labels p t.val)
  let xs:=typedCrossings p t
  let pair:=Occurrence.item p.T i
  have count_:xs.length=C p i:=coord_count p t
  have tracks (j:Fin (labels p t.val).length) (r:Fin 4):Phase.rail s P j r=rail p t.val (idAt p t.val j) r:=
    match_.tracks j (by simpa only [labels,List.length_map] using j.isLt) r
  have owners:Phase.port s P ((Base.wired p.n p.m).signal pair.val.1)=ownerSlot p t.val (Compiler.owner p i):=
    match_.owners _
  have clauses:Phase.port s P ((Base.wired p.n p.m).signal pair.val.2)=clauseSlot p i:=
    match_.clauses i (by simp [i])
  have rank_:(rank p i).val=t.val:=by simp [i]
  have link_:=links_eq p i
  simp only [rank_] at link_
  rw [Phase.stageOps s P pair xs (Schedule.unique_ ..),count_,owners,clauses,match_.slots,link_]
  unfold sourcePhase
  rw [List.append_assoc]
  apply congrArg₂ List.append
  · rw [←mapped_crossings t,List.flatMap_map]
    apply congrArg (List.flatMap · xs)
    funext j;apply congrArg List.ofFn;funext r
    exact congrArg Op.single ((tracks j r).trans (by rw [rank_]))
  · rfl
end Paper7.DegreeThreeHamiltonian.PlaneCross.Address
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.phase_eq

