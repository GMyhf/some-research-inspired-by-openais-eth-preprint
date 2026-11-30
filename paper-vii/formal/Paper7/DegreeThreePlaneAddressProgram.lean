import Paper7.DegreeThreePlaneAddressCrossings

/-! Every chronological phase prints four old-rail splits for each crossing
and then one ladder per rail plus the final ladder to the clause port. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Address
open scoped Classical
open Ordinals SourceAddress SourceAddress.Commands Physical
variable {p:Input} {k:ℕ}
def sourcePhase (p:Input) (i:A p):List Op:=
  ((crossings p i).flatMap fun j=>List.ofFn fun r:Fin 4=>Op.single (rail p (rank p i).val j r))++
  ((crossings p i).flatMap fun j=>List.ofFn fun r:Fin 4=>let d:=4*offset p i j+r.val
                                             Op.link (first p i d) (last_ p i d))++
  [.link (first p i (4*C p i)) (clauseSlot p i)]
theorem four_one (f:Fin 4→Term k) (v:Vars k p):(four (fun r=>one (f r))).eval p v=List.ofFn (fun r=>Op.single ((f r).eval p v)):=by
  change [Op.single ((f 0).eval p v),.single ((f 1).eval p v),.single ((f 2).eval p v),.single ((f 3).eval p v)]=_
  rfl
theorem four_two (f g:Fin 4→Term k) (v:Vars k p):(four (fun r=>two (f r) (g r))).eval p v=List.ofFn (fun r=>Op.link ((f r).eval p v) ((g r).eval p v)):=by
  let op:=fun r=>Op.link ((f r).eval p v) ((g r).eval p v)
  change [op 0,op 1,op 2,op 3]=List.ofFn op
  rfl
theorem filter_flat {α β:Type} (l:List α) (P:α→Prop) [DecidablePred P] (b:α→List β):
    (l.flatMap (fun j=>if P j then b j else []))=(l.filter (fun j=>decide (P j))).flatMap b:=by
  induction l with
  | nil=>rfl
  | cons a xs ih=>by_cases h:P a <;> simp [h,ih]
theorem scan_filtered {β:Type} (P:A p→Prop) [DecidablePred P] (b:A p→List β):
    (List.ofFn (fun j=>if P j then b j else [])).flatten=
      ((List.finRange (Compiler.count p)).filter (fun j=>decide (P j))).flatMap b:=by
  rw [List.ofFn_eq_map,←List.flatMap_def,filter_flat]
theorem gate_bit (s:Term k) (b:Commands k) (v:Vars k p) {P:Prop} (val:s.eval p v=bit P):
    (gate s b).eval p v=if P then b.eval p v else []:=by
  by_cases h:P <;>simp [gate,val,bit,h]
theorem eval_track (v:Vars k p) (i j:Fin k):(trackCommands i j).eval p v=
    if cuts p (v i) (v j) then List.ofFn (fun r:Fin 4=>Op.single (rail p (rank p (v i)).val (v j) r)) else []:=by
  rw [trackCommands,gate_bit _ _ _ (eval_crossed ..),four_one]
  simp only [eval_railSlot]
theorem eval_pairs (v:Vars k p) (i j:Fin k):(linkCommands i j).eval p v=
    if cuts p (v i) (v j) then List.ofFn (fun r:Fin 4=>let d:=4*offset p (v i) (v j)+r.val
        Op.link (first p (v i) d) (last_ p (v i) d)) else []:=by
  rw [linkCommands,gate_bit _ _ _ (eval_crossed ..),four_two]
  simp only [eval_linkA,eval_linkB,eval_delta]
theorem eval_phase (v:Vars k p) (i:Fin k):(phase i).eval p v=sourcePhase p (v i):=by
  simp only [phase,append,scan,eval_track,eval_pairs,Fin.cons_zero,Fin.cons_succ,scan_filtered,two,
    eval_linkA,times,mul_,num,eval_count]
  change _++(_++[Op.link (first p (v i) (4*C p (v i))) (clauseSlot p (v i))])=_
  simp only [sourcePhase,crossings,List.append_assoc]
theorem filter_single {n} (a:Fin n):((List.finRange n).filter (fun i=>decide (i=a)))=[a]:=by
  apply List.ext_get
  · have ndup:=((List.nodup_finRange n).filter (fun i=>decide (i=a)))
    have eq_:((List.finRange n).filter (fun i=>decide (i=a))).toFinset={a}:=by ext b;simp
    rw [←List.toFinset_card_of_nodup ndup,eq_];simp
  · intro j hj hj'
    have mem:=List.get_mem ((List.finRange n).filter (fun i=>decide (i=a))) ⟨j,hj⟩
    have hit:=List.mem_filter.mp mem |>.2
    have zero:j=0:=by simp at hj';omega
    subst j
    exact of_decide_eq_true hit
theorem single_scan (a:A p) (f:A p→List Op):
    (List.ofFn (fun i=>if i=a then f i else [])).flatten=f a:=by
  rw [scan_filtered (p:=p) (fun i=>i=a) f,filter_single,List.flatMap_singleton]
theorem eval_selected (v:Vars 1 p) (j:A p):
    (gate (same (ordinal_ 0) (elt 1)) (phase 0)).eval p (Fin.cons j v)=
      if j=order p (v 0) then sourcePhase p j else []:=by
  have s:(same (ordinal_ 0) (elt 1)).eval p (Fin.cons j v)=bit (j=order p (v 0)):=by
    rw [eval_same,eval_ordinal]
    apply congrArg bit;apply propext
    change (rank p j).val=(v 0).val ↔ j=order p (v 0)
    constructor
    · intro h;exact (order_rank p j).symm.trans (congrArg (order p) (Fin.ext h))
    · rintro rfl;simp
  rw [gate_bit _ _ _ s,eval_phase,Fin.cons_zero]
  split_ifs <;>simp_all
theorem eval_ops (p:Input):SourceAddress.ops p=(ordered p).flatMap (sourcePhase p):=by
  change (List.ofFn fun t:A p=>(List.ofFn fun j:A p=>
    (gate (same (ordinal_ 0) (elt 1)) (phase 0)).eval p (Fin.cons j (Fin.cons t Fin.elim0))).flatten).flatten=_
  simp only [eval_selected,Fin.cons_zero]
  have h (t:A p):(List.ofFn fun j=>if j=order p t then sourcePhase p j else []).flatten=sourcePhase p (order p t):=single_scan _ _
  calc
    _=(List.ofFn (fun t:A p=>sourcePhase p (order p t))).flatten:=by
      apply congrArg List.flatten;apply congrArg List.ofFn;funext t;exact h t
    _=_:=by simp only [ordered,List.ofFn_eq_map,List.flatMap_def,List.map_map,Function.comp_def]
end Paper7.DegreeThreeHamiltonian.PlaneCross.Address
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.eval_ops

