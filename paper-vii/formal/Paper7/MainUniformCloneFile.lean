import Paper7.MainUniformCloneOrbitFile
import Paper7.MainUniformCloneSemantics

/-! The same ordinary program emits the two real cloned incidence
columns, signed body, all cycle links and all marker names. -/
noncomputable section
namespace Paper7.MainUniform.CloneIncidence.Plain
open ScheduledLeaf MarkedIncidence NativeDfsControl NativeDfsControl.Files Numbers Labels
open scoped BigOperators
theorem N_:Numbers.N file N:=plus (arg 0) (arg 2)
theorem F_:Numbers.N file clauses:=plus (arg 1) N_
theorem I_:Numbers.N file sites:=plus (arg 2) (plus N_ N_)
theorem twoLists (m n:ℕ) (f:Fin m⊕Fin n→A):
    List.ofFn (fun i:Fin (m+n)=>f (finSumFinEquiv.symm i))=List.ofFn (fun j=>f (.inl j))++List.ofFn (fun j=>f (.inr j)):=by
  rw [List.ofFn_add];congr 1
  · apply congrArg List.ofFn;funext j;change f (finSumFinEquiv.symm (Fin.castAdd n j))=_;rw [finSumFinEquiv_symm_apply_castAdd]
  · apply congrArg List.ofFn;funext j;change f (finSumFinEquiv.symm (Fin.natAdd m j))=_;rw [finSumFinEquiv_symm_apply_natAdd]
theorem split (p:Plain) (f:p.Port→A):
    List.ofFn (fun i=>f (p.position.symm i))=List.ofFn (fun j=>f (.inl j))++
      (List.ofFn (fun j=>f (.inr (.inl j)))++List.ofFn (fun j=>f (.inr (.inr j)))):=by
  let g:=fun a:Fin p.I⊕Fin (p.N+p.N)=>f ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).symm a)
  apply (twoLists p.I (p.N+p.N) g).trans
  exact congrArg (List.ofFn (fun j=>f (.inl j))++·) (twoLists p.N p.N (fun j=>f (.inr j)))
theorem block_eq (w n:ℕ) (f:Fin n→ℕ):bank w n (expand f)=(List.ofFn (fun i=>cell w (f i))).flatten:=by
  change (List.range n).flatMap (fun i=>cell w (expand f i))=_
  rw [←List.map_coe_finRange,List.flatMap_map,List.ofFn_eq_map,←List.flatMap_def]
  apply List.flatMap_congr;intro i _;exact congrArg (cell w) (expanded f i)
theorem array_ {α:Type} {src:α→Word} {w n:α→ℕ} (f:(x:α)→Fin (n x)→ℕ) (fit:∀x i,f x i≤w x) (width:Numbers.N src w) (len:Numbers.N src n)
    (item:Numbers.N (fun z:Σx,Fin (n x)=>pair (src z.1) (tally z.2.val)) (fun z=>f z.1 z.2)):
    Computes src (fun x=>(List.ofFn (fun i=>cell (w x) (f x i))).flatten):=by
  let ask:=fun z:Σx,Fin (n x)=>pair (src z.1) (tally z.2.val)
  have wr:Numbers.N ask (w∘Sigma.fst):=(copy ask).computes.first.then_ (width.reindex Sigma.fst)
  exact Records.joined_ src n (fun x i=>cell (w x) (f x i)) len (store_cell ask _ _ (fun z=>fit z.1 z.2) wr item)

abbrev PositionQ:=Σp:Plain,Fin p.I
abbrev NameQ:=Σp:Plain,Fin p.N
def rawPos (z:PositionQ):Word:=pair z.1.file (tally z.2.val)
def rawName (z:NameQ):Word:=pair z.1.file (tally z.2.val)
theorem pv:Computes rawPos (file∘Sigma.fst):=(copy rawPos).computes.first
theorem nv:Computes rawName (file∘Sigma.fst):=(copy rawName).computes.first
theorem pi_:Numbers.N rawPos (fun z=>z.2.val):=(copy rawPos).computes.second
theorem ni_:Numbers.N rawName (fun z=>z.2.val):=(copy rawName).computes.second

theorem column (f:(p:Plain)→p.Port→Fin (w p)) (width:Numbers.N file w)
    (left:Numbers.N rawPos (fun z=>(f z.1 (.inl z.2)).val)) (a:Numbers.N rawName (fun z=>(f z.1 (.inr (.inl z.2))).val))
    (b:Numbers.N rawName (fun z=>(f z.1 (.inr (.inr z.2))).val)):
    Computes file (fun p=>bank (w p) p.sites (expand (fun j=>(f p (p.position.symm j)).val))):=by
  have l:=array_ (fun p:Plain=>fun i:Fin p.I=>(f p (.inl i)).val) (fun _ i=>(f _ (.inl i)).isLt.le) width (arg 2) left
  have r:=array_ (fun p:Plain=>fun i:Fin p.N=>(f p (.inr (.inl i))).val) (fun _ i=>(f _ (.inr (.inl i))).isLt.le) width N_ a
  have s:=array_ (fun p:Plain=>fun i:Fin p.N=>(f p (.inr (.inr i))).val) (fun _ i=>(f _ (.inr (.inr i))).isLt.le) width N_ b
  apply (l.append (r.append s)).congr;intro p
  rw [block_eq]
  have e:=p.split (fun j=>cell (w p) (f p j).val)
  simpa only [List.flatten_append] using (congrArg List.flatten e).symm

theorem variables_:Computes file (fun p=>bank p.N p.sites (expand (fun i=>(p.clone.var i).val))):=by
  apply column vAt N_
  · exact plus (pv.then_ ((arg 0).reindex Sigma.fst)) pi_
  · exact ni_
  · exact Cursor.computed.reindex (fun z:NameQ=>(⟨z.1,z.2⟩:Cursor))
theorem factors_:Computes file (fun p=>bank p.clauses p.sites (expand (fun i=>(p.clone.fac i).val))):=by
  have shift:=plus (nv.then_ ((arg 1).reindex Sigma.fst)) ni_
  have old:Numbers.N rawPos (fun z=>(z.1.fac z.2).val):=fac_ (fun z:PositionQ=>z.1) (fun z=>z.2) pv pi_
  exact column fAt F_ old shift shift
theorem signs_:Computes file (fun p=>List.ofFn p.clone.sign):=by
  have source_:Computes file (fun p=>List.ofFn p.sign):=(copy file).computes.second.second.first
  have fs:Computes file (fun p=>List.replicate p.N false):=(N_.then_ (substitute _ (fun _=>[false])).computes).congr (fun p=>fill_false p.N)
  apply (source_.append (fs.append N_)).congr;intro p
  have e:=p.split p.sAt
  simpa only [clone,Function.comp_def,sAt,Sum.elim_inl,Sum.elim_inr,List.ofFn_const,tally] using e.symm
theorem markers_:Computes file (fun p=>Records.serial (List.ofFn p.clone.record)):=by
  let row:Word:=pair (entry (none:Option (Fin 0))) (entry (none:Option (Fin 0)))
  have old:Computes file (fun p=>Records.serial (List.ofFn p.record)):=(copy file).computes.second.second.second
  have filler:=Records.table file Plain.I (fun _ _=>row) (arg 2) (constant rawPos row).computes
  apply (old.append filler).congr;intro p
  have e:List.ofFn p.clone.record=List.ofFn p.record++List.replicate p.I row:=by
    let get:=fun a:p.Name=>pair (entry (a.elim (fun v=>p.pin v false) (fun _=>none))) (entry (a.elim (fun v=>p.pin v true) (fun _=>none)))
    apply (twoLists p.V p.I get).trans
    change List.ofFn p.record++List.ofFn (fun _:Fin p.I=>row)=_
    rw [List.ofFn_const]
  simp only [List.ofFn_const,e,Records.serial,List.flatMap_append]

theorem printed:Computes file (Formula.file∘clone):=
  (N_.both (F_.both (I_.both ((arg 3).both (constant file []).computes)))).both ((variables_.both factors_).both (signs_.both markers_))
end Paper7.MainUniform.CloneIncidence.Plain
#print axioms Paper7.MainUniform.CloneIncidence.Plain.printed
