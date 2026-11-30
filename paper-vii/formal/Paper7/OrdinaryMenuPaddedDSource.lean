import Paper7.OrdinaryMenuPaddedArity
import Paper7.OrdinaryMenuPublicRank
import Paper7.NativeGraphChosenLayout
import Paper7.AlgebraTwoPrinted

/-! The Appendix D labels are the original deterministic chooser's output
on the actual named endpoints. The two orders are supplied by the literal
input reader; no auxiliary layout is chosen in the lower-bound proof. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.NamedD
open DefinitionalCNF CNFCloning OrdinaryPermissions SourceFormula OrdinaryMenuPublic
open NativeGraphLabels SourceUnions HeavyWords
open scoped Classical
variable {X:Type} [DecidableEq X]

theorem side_degree (F:CNF X) (varNames:∀x,occurrences F x≤3)
    (clauses:∀c∈F,c.length≤3) (v:Nodes F):
    Fintype.card {p:Position F×Bool//sideOwner F p=v}≤3:=by
  rcases v with x|c
  · let f:CNFCloning.Fiber F x→{p:Position F×Bool//sideOwner F p=Sum.inl x}:=
      fun p=>⟨(p.val,false),congrArg Sum.inl p.property⟩
    have onto:Function.Surjective f:=by
      rintro ⟨⟨p,b⟩,h⟩
      cases b with
      | false=>exact ⟨⟨p,Sum.inl.inj h⟩,rfl⟩
      | true=>exact False.elim (Sum.noConfusion h)
    exact (Fintype.card_le_of_surjective f onto).trans
      ((NormalBarrier.CircuitOrdinary.occurrences_card F x).trans_le (varNames x))
  · let f:Fin F[c].length→{p:Position F×Bool//sideOwner F p=Sum.inr c}:=
      fun j=>⟨(⟨c,j⟩,true),rfl⟩
    have onto:Function.Surjective f:=by
      rintro ⟨⟨⟨q,j⟩,b⟩,h⟩
      cases b with
      | false=>exact False.elim (Sum.noConfusion h)
      | true=>
        have eq_:q=c:=Sum.inr.inj h
        subst q
        exact ⟨j,rfl⟩
    exact (Fintype.card_le_of_surjective f onto).trans
      ((Fintype.card_fin _).trans_le (clauses _ (List.getElem_mem ..)))

def subdivisionFiber (F:CNF X) (p:Position F):
    {z:Position F×Bool//z.1=p}≃Bool where
  toFun z:=z.val.2
  invFun b:=⟨(p,b),rfl⟩
  left_inv:=by rintro ⟨⟨q,b⟩,h⟩;cases h;rfl
  right_inv:=fun _=>rfl

variable (F:CNF X) (varNames:Order X) (positions:Order (Position F))
abbrev nodes:=varNames.sum (Order.fin F.length)
abbrev edges {P:Type} (positions:Order P):=positions.prod Order.bool
def left (j:Fin (edges positions).n):Fin (nodes F varNames).n:=
  (nodes F varNames).name.symm (sideOwner F ((edges positions).name j))
def right (j:Fin (edges positions).n):Fin positions.n:=
  positions.name.symm ((edges positions).name j).1

theorem left_degree (small:∀x,occurrences F x≤3) (width:∀c∈F,c.length≤3)
    (v:Fin (nodes F varNames).n):
    Fintype.card {j:Fin (edges positions).n//left F varNames positions j=v}≤3:=by
  let e:{j:Fin (edges positions).n//left F varNames positions j=v}≃
      {p:Position F×Bool//sideOwner F p=(nodes F varNames).name v}:=
    (edges positions).name.subtypeEquiv (fun j=>by
      change (nodes F varNames).name.symm (sideOwner F ((edges positions).name j))=v ↔ _
      constructor
      · intro h;simpa only [Equiv.apply_symm_apply] using congrArg (nodes F varNames).name h
      · intro h;simpa only [Equiv.symm_apply_apply] using congrArg (nodes F varNames).name.symm h)
  rw [Fintype.card_congr e]
  exact side_degree F small width _

omit [DecidableEq X] in
theorem right_degree (v:Fin positions.n):
    Fintype.card {j:Fin (edges positions).n//right F positions j=v}≤3:=by
  let e:{j:Fin (edges positions).n//right F positions j=v}≃
      {p:Position F×Bool//p.1=positions.name v}:=
    (edges positions).name.subtypeEquiv (fun j=>by
      change positions.name.symm ((edges positions).name j).1=v ↔ _
      constructor
      · intro h;simpa only [Equiv.apply_symm_apply] using congrArg positions.name h
      · intro h;simpa only [Equiv.symm_apply_apply] using congrArg positions.name.symm h)
  rw [Fintype.card_congr (e.trans (subdivisionFiber F (positions.name v))),Fintype.card_bool]
  decide

def oldLabel (a:ℕ) (v:Nodes F):Fin a→Fin 64:=
  finalWord (left F varNames positions) (right F positions) (.inl ((nodes F varNames).name.symm v))
def subdivisionLabel (a:ℕ) (p:Position F):Fin a→Fin 64:=
  finalWord (left F varNames positions) (right F positions) (.inr (positions.name.symm p))
def fullCell (a:ℕ) (p:Position F×Bool):
    (Fin a→Fin 64)×(Fin a→Fin 64):=
  (oldLabel F varNames positions a (sideOwner F p),subdivisionLabel F varNames positions a p.1)

omit [DecidableEq X] in
theorem counted (a:ℕ) (r c:Fin a→Fin 64):
    size (fullCell F varNames positions a) (r,c)=
      NativePhysicalSlots.Packing.load (graphTag (left F varNames positions) (right F positions) a) (r,c):=by
  rw [show NativePhysicalSlots.Packing.load
      (graphTag (left F varNames positions) (right F positions) a) (r,c)=
      SourceFilling.load
        ((fun v=>finalWord (left F varNames positions) (right F positions) (.inl v))∘left F varNames positions)
        ((fun v=>finalWord (left F varNames positions) (right F positions) (.inr v))∘right F positions)
        r c from NativePhysicalSlots.Packing.original_load ..]
  exact Fintype.card_congr ((edges positions).name.symm.subtypeEquiv (fun p=>by
    simp only [Function.comp_apply,left,right,Equiv.apply_symm_apply,fullCell,
      oldLabel,subdivisionLabel,Prod.ext_iff]))

theorem collision (a:ℕ) (small:∀x,occurrences F x≤3) (width:∀c∈F,c.length≤3)
    (z:(Fin a→Fin 64)×(Fin a→Fin 64)):
    ((size (fullCell F varNames positions a) z:ℚ)-
      Fintype.card (Position F×Bool)/(Fintype.card ((Fin a→Fin 64)×(Fin a→Fin 64))))^2
      ≤2*Fintype.card (Position F×Bool)*3:=by
  rcases z with ⟨r,c⟩
  rw [counted]
  have count:(edges positions).n=Fintype.card (Position F×Bool):=(edges positions).length_eq
  have classes:NativePhysicalSlots.Packing.classes a=
      Fintype.card ((Fin a→Fin 64)×(Fin a→Fin 64)):=by
    simp only [NativePhysicalSlots.Packing.classes,NativePhysicalSlots.Packing.W,
      Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  have h:=NativeGraphLabels.original_collision (left F varNames positions) (right F positions)
    3 (left_degree F varNames positions small width) (right_degree F positions) (r,c)
  simpa only [count,classes] using h

end Paper7.OrdinaryMenuCore.Padded.NamedD
#print axioms Paper7.OrdinaryMenuCore.Padded.NamedD.side_degree
#print axioms Paper7.OrdinaryMenuCore.Padded.NamedD.collision
