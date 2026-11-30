import Paper7.RegionSquareFamily
/-! Independent propositional semantics of the original signed clauses.
Private literal names refer to a particular block and public names to the
one assignment shared by every block. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open CircuitBlocks.SparseCSP NativeDfsControl.Files
attribute [local instance] Classical.propDecidable

def Block.clauseHolds (q:Block b) (j:Fin q.clauses) (y:Fin (publicWidth b)→Bool) (x:Fin b→Bool):Prop:=
  (∃r:Fin q.I,q.clause r=j ∧ x (q.name r)=q.sign r) ∨
  ∃u:Fin (publicWidth b),q.shared j (y u) u=true

theorem test_words (x p m:Fin n→Bool):satRow (List.ofFn x) (List.ofFn p) (List.ofFn m)=true ↔
    ∃i:Fin n,(x i=true ∧ p i=true) ∨ (x i=false ∧ m i=true):=by
  rw [satRow,decide_eq_true_eq]
  constructor
  · rintro ⟨i,h⟩
    have fit:i.val<n:=by simpa using i.isLt
    let j:Fin n:=⟨i.val,fit⟩
    exact ⟨j,by simpa only [List.getElem_ofFn,List.getElem?_ofFn,dif_pos fit,Option.getD_some] using h⟩
  · rintro ⟨i,h⟩
    refine ⟨⟨i.val,by simp⟩,?_⟩
    simpa only [List.getElem_ofFn,List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some] using h

theorem mapped {α:Type} (xs:List α) (f:α→Bool):xs.map f=List.ofFn (fun i:Fin xs.length=>f (xs.get i)):=by
  apply List.ext_getElem <;>simp

theorem clause_meaning (q:Block b) (j:Fin q.clauses) (y:Fin (publicWidth b)→Bool) (x:Fin b→Bool):
    q.eval y j ((q.shape.scope j).map x)=true ↔ q.clauseHolds j y x:=by
  let rs:=q.shape.occurrences j
  let xx:=fun i:Fin rs.length=>x (q.name (rs.get i))
  let sg:=fun (a:Bool) (i:Fin rs.length)=>decide (q.sign (rs.get i)=a)
  let xv:=Fin.append xx y
  let pv:=Fin.append (sg true) (q.shared j true)
  let nv:=Fin.append (sg false) (q.shared j false)
  have source:((q.shape.scope j).map x)++List.ofFn y=List.ofFn xv:=by
    rw [List.ofFn_fin_append];apply congrArg (·++List.ofFn y)
    change (rs.map q.name).map x=_
    rw [List.map_map];exact mapped .. 
  have masks (a:Bool):q.mask j a=List.ofFn (Fin.append (sg a) (q.shared j a)):=by
    rw [List.ofFn_fin_append];apply congrArg (·++List.ofFn (q.shared j a)) 
    change (rs.map q.sign).map (fun z=>decide (z=a))=_
    rw [List.map_map];exact mapped ..
  have own (i:Fin rs.length):q.clause (rs.get i)=j:=by
    have mem:rs.get i∈rs:=List.get_mem rs i
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  change satRow _ _ _=true ↔ _
  rw [source,masks true,masks false,test_words]
  change (∃i:Fin (rs.length+publicWidth b),(xv i=true ∧ pv i=true) ∨ (xv i=false ∧ nv i=true)) ↔ _
  have private_ (i:Fin rs.length):
      ((xv (i.castAdd _)=true ∧ pv (i.castAdd _)=true) ∨ (xv (i.castAdd _)=false ∧ nv (i.castAdd _)=true)) ↔
      x (q.name (rs.get i))=q.sign (rs.get i):=by
    simp only [xv,pv,nv,Fin.append_left,xx,sg,decide_eq_true_eq]
    cases x (q.name (rs.get i)) <;>cases q.sign (rs.get i) <;>decide
  have public_ (u:Fin (publicWidth b)):
      ((xv (Fin.natAdd _ u)=true ∧ pv (Fin.natAdd _ u)=true) ∨ (xv (Fin.natAdd _ u)=false ∧ nv (Fin.natAdd _ u)=true)) ↔
      q.shared j (y u) u=true:=by
    simp only [xv,pv,nv,Fin.append_right]
    cases y u <;>simp
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.addCases (fun v hv=>Or.inl ⟨rs.get v,own v,(private_ v).mp hv⟩) (fun u hu=>Or.inr ⟨u,(public_ u).mp hu⟩) i
  · rintro (⟨r,owner,sat⟩|⟨u,lit⟩)
    · have mem:r∈rs:=List.mem_filter.mpr ⟨List.mem_finRange r,decide_eq_true owner⟩
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp mem
      exact ⟨i.castAdd _,(private_ i).mpr (hi ▸ sat)⟩
    · exact ⟨Fin.natAdd _ u,(public_ u).mpr lit⟩

def Instance.satisfies (s:Instance) (a:s.Assignment):Prop:=∀i j,(s.block i).clauseHolds j a.1 (a.2 i)
theorem original_count (s:Instance):s.count=Nat.card {a:s.Assignment//s.satisfies a}:=by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight;intro a
  exact forall_congr' (fun i=>forall_congr' (fun j=>clause_meaning (s.block i) j a.1 (a.2 i)))

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.clause_meaning
#print axioms Paper7.RegionHierarchy.Square.original_count
