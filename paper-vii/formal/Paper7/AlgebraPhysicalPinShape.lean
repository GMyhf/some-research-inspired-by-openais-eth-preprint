import Paper7.AlgebraFixedClauseShape
import Paper7.AlgebraPhysicalPermissions

/-! Repaint the actual ordinary permission instance on one static
physical clone family. In its only data-dependent clause a supplied bit
changes the unary literal sign; both ends of every binary implication,
all other clauses and every physical identity are common. -/

namespace Paper7.HCPermissions

open DefinitionalCNF OrdinaryPermissions FixedClause OccurrenceCycle PermanentEncoding HamiltonianWitness
open scoped BigOperators Classical

variable {V I:Type}

def shade (s:I→Bool) (c:Clause (V⊕I)) (q:Literal (V⊕I)) : Bool :=
  if c.length=1 then Sum.elim (fun _=>q.2) s q.1 else q.2

def recolor (s:I→Bool) (c:Clause (V⊕I)) := c.map (fun q=>(q.1,shade s c q))

theorem original_kept (s:I→Bool) (F:CNF V) :
    (rename Sum.inl F).map (recolor s)=rename Sum.inl F := by
  unfold rename
  rw [List.map_map]
  apply List.map_congr_left;intro c _
  simp [recolor,shade,List.map_map,Function.comp_def]

theorem gates_recolored (q:V) (i:I) (a v:Bool) (s:I→Bool) :
    (gates q i a v).map (recolor s)=gates q i a (s i) := by simp [gates,recolor,shade]

theorem all_recolored [Fintype I] (F:CNF V) (q:I→V) (w v s:I→Bool) :
    (add F q w v).map (recolor s)=add F q w s := by
  rw [add,List.map_append,original_kept,add]
  simp [enumerate,List.map_flatten,List.map_ofFn,Function.comp_def,gates_recolored]

def atPos (F:CNF (V⊕I)) (s:I→Bool) (p:CNFCloning.Position F) := shade s F[p.1] F[p.1][p.2]

theorem by_positions (F:CNF (V⊕I)) (s:I→Bool) : repaint F (atPos F s)=F.map (recolor s) := by
  unfold repaint
  calc
    _=List.ofFn (fun c:Fin F.length=>recolor s F[c]) := by
      congr 1;funext c
      exact List.ofFn_getElem_eq_map F[c] (fun q=>(q.1,shade s F[c] q))
    _=_:=List.ofFn_getElem_eq_map F (recolor s)

variable {N K:ℕ} (G:Fin N→Fin N→Bool) (root:Fin N)
noncomputable def template := raw (K:=K) G root (fun _=>true) (fun _ _=>true)
noncomputable def immutable (s:P (K:=K) G→Bool) := graph (template (K:=K) G root) (atPos _ s)

theorem repainted (v:Edge G→Bool) (u:Edge G→Fin K→Bool) :
    repaint (template G root) (atPos _ (bits v u))=raw G root v u := by rw [by_positions];exact all_recolored .. 

noncomputable def model_fixed (v:Edge G→Bool) (u:Edge G→Fin K→Bool) :
    model (immutable G root (bits v u)) ≃ model (raw G root v u) :=
  (models (template G root) (atPos _ (bits v u)) (raw_used G root _ _)).trans (Equiv.cast (congrArg model (repainted G root v u)))

theorem invariant (s t:P (K:=K) G→Bool) : incidences (immutable G root s)=incidences (immutable G root t) :=fixed .. 

theorem source_sign (F:CNF (V⊕I)) (s:I→Bool) (p:CNFCloning.Position F) :
    atPos F s p=if F[p.1].length=1 then
      Sum.elim (fun _=>F[p.1][p.2].2) s (CNFCloning.owner F p) else F[p.1][p.2].2 := rfl

theorem full_cube (rep:Edge G→Fin K) (A:Edge G→Bool) :
    Fintype.card (model (immutable G root (bits (fun _=>true) (fun e i=>if i=rep e then A e else true))))=
      Fintype.card {c:CycleSet (src G) (dst G) //∀e,c.val.val e=true→A e=true} := by
  apply Fintype.card_congr
  refine ((model_fixed G root _ _).trans (availability G root _)).trans (Equiv.subtypeEquivRight (fun c=>?_))
  constructor
  · intro h e he;simpa using h e he (rep e)
  · intro h e he i;simp [h e he]

theorem only_one (j:Fin K) (A:Edge G→Bool) :
    Fintype.card (model (immutable G root (bits (fun e=>!(A e)) (fun e i=>if i=j then A e else true))))=
      if ∃c:CycleSet (src G) (dst G),c.val.val=A then 1 else 0 :=
  (Fintype.card_congr (model_fixed ..)).trans (hard_count G root j A)

#print axioms repainted
#print axioms invariant
#print axioms source_sign
#print axioms full_cube
#print axioms only_one

end Paper7.HCPermissions
