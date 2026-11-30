import ChronologicalWire
import Paper7.AlgebraPermissionExposedSourceOrdinal
import ChronologicalPorts
-- SECTION ChronologicalWireRanks

noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalWire
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open Paper7.DiagonalCompose.ChronologicalConcrete

theorem old_lengths (q : SignedThree) : (old q).map List.length = q.cnf.map List.length := by
  rw [old,List.map_ofFn]
  have eq : List.length ∘ oldClause q = fun c : Fin q.cnf.length=>q.cnf[c].length := by
    funext c
    exact List.length_ofFn
  rw [eq]
  exact List.ofFn_getElem_eq_map q.cnf List.length

theorem cycle_lengths (q : SignedThree) :
    (List.ofFn (cycle q)).map List.length = List.replicate (K q) 2 := by
  rw [List.map_ofFn]
  have eq : List.length ∘ cycle q = fun _ : Carrier q=>2 := rfl
  rw [eq,List.ofFn_const]
  rfl

def oldIndex (q : SignedThree) (c : Fin q.cnf.length) : Fin (F q).length :=
  ⟨c.val,by rw [(shapes q).1]; have h:=c.isLt;omega⟩

theorem old_clause (q : SignedThree) (c : Fin q.cnf.length) :
    (F q)[oldIndex q c]=oldClause q c := by
  have fit : (oldIndex q c).val < (old q).length := by
    simp [old,oldIndex]
  change (old q++List.ofFn (cycle q))[(oldIndex q c).val]=_
  rw [List.getElem_append_left fit]
  simp [old,oldIndex]

def cycleIndex (q : SignedThree) (i : Carrier q) : Fin (F q).length :=
  ⟨q.cnf.length+i.val,by rw [(shapes q).1];have h:=i.isLt;omega⟩

theorem cycle_clause (q : SignedThree) (i : Carrier q) :
    (F q)[cycleIndex q i]=cycle q i := by
  have fit : (old q).length ≤ (cycleIndex q i).val := by simp [old,cycleIndex]
  have idx : (cycleIndex q i).val-(old q).length=i.val := by simp [old,cycleIndex]
  change (old q++List.ofFn (cycle q))[(cycleIndex q i).val]=_
  rw [List.getElem_append_right fit,List.getElem_ofFn]
  congr 1
  exact Fin.ext idx

def embedOld (q : SignedThree) (p : Position q.cnf) : Position (F q) :=
  ⟨oldIndex q p.1,⟨p.2.val,by rw [old_clause]; simp [oldClause]⟩⟩

def embedCycle (q : SignedThree) (i : Carrier q) (b : Fin 2) : Position (F q) :=
  ⟨cycleIndex q i,⟨b.val,by rw [cycle_clause]; exact b.isLt⟩⟩

theorem old_rank (q : SignedThree) (p : Position q.cnf) :
    (numbering (F q) (embedOld q p)).val=(numbering q.cnf p).val := by
  rw [PermissionExposedSourceOrdinal.position,PermissionExposedSourceOrdinal.position]
  have t : p.1.val≤(old q).length := by simp [old, Nat.le_of_lt p.1.isLt]
  change total ((old q++List.ofFn (cycle q)).take p.1.val)+p.2.val =
    total (q.cnf.take p.1.val)+p.2.val
  rw [List.take_append_of_le_length t]
  unfold total
  simp only [List.map_take,old_lengths]

theorem cycle_rank (q : SignedThree) (i : Carrier q) (b : Fin 2) :
    (numbering (F q) (embedCycle q i b)).val=total q.cnf+2*i.val+b.val := by
  rw [PermissionExposedSourceOrdinal.position]
  change total ((old q++List.ofFn (cycle q)).take (q.cnf.length+i.val))+b.val = _
  have hm : (old q).length=q.cnf.length := by simp [old]
  rw [←hm,List.take_length_add_append]
  change total (old q ++ (List.ofFn (cycle q)).take i.val)+b.val = _
  unfold total
  rw [List.map_append,List.sum_append,old_lengths,List.map_take,cycle_lengths]
  have h : i.val≤K q := i.isLt.le
  simp [List.take_replicate,Nat.min_eq_left h,Nat.mul_comm]

theorem nth_eq {A : Type} {l r : List A} (eq : l=r) (i : Nat)
    (hl : i<l.length) (hr : i<r.length) : l[i]=r[i] := by subst r; rfl

theorem old_literal (q : SignedThree) (p : Position q.cnf) :
    (F q)[(embedOld q p).1][(embedOld q p).2]=(copyId q p,q.cnf[p.1][p.2].2) := by
  rcases p with ⟨c,j⟩
  have hj : j.val < (oldClause q c).length := by simp [oldClause]
  have hc : j.val < (F q)[oldIndex q c].length := by rw [old_clause]; exact hj
  change ((F q)[oldIndex q c])[j.val]'hc=_
  apply (nth_eq (old_clause q c) j.val hc hj).trans
  unfold ChronologicalConcrete.oldClause
  rw [List.getElem_ofFn]

theorem cycle_literal (q : SignedThree) (i : Carrier q) (b : Fin 2) :
    (F q)[(embedCycle q i b).1][(embedCycle q i b).2]=
      if b.val=0 then (i,false) else (step q i,true) := by
  have hx : b.val < (cycle q i).length := b.isLt
  have hc : b.val < (F q)[cycleIndex q i].length := by rw [cycle_clause]; exact hx
  change ((F q)[cycleIndex q i])[b.val]'hc=_
  refine (nth_eq (cycle_clause q i) b.val hc hx).trans ?_
  fin_cases b <;> rfl

#print axioms old_rank
#print axioms cycle_rank
#print axioms old_literal
#print axioms cycle_literal
end Paper7.DiagonalCompose.ChronologicalWire

-- SECTION ChronologicalWireOwners

noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalWire
open DefinitionalCNF CNFCloning PermissionDiagonalOrder CNFPortNetwork SourceFormula
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open Paper7.DiagonalCompose.ChronologicalConcrete

theorem left_variable (q : SignedThree) (a : Carrier q) (x : Fin (vc q)) (eq : x.val=a.val) :
    left q x=Sum.inl a := by
  apply (left q).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  exact eq

theorem left_clause (q : SignedThree) (c : Fin (F q).length) (x : Fin (vc q))
    (eq : x.val=K q+c.val) : left q x=Sum.inr c := by
  apply (left q).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  exact eq

theorem wire_fst_at (q : SignedThree) (e : Fin (ec q)) (j : Position (F q))
    (r : (numbering (F q) j).val=e.val/2) : (wire q e).1=j := by
  apply (numbering (F q)).injective
  change (numbering (F q)) ((numbering (F q)).symm _) = _
  rw [Equiv.apply_symm_apply]
  exact Fin.ext r.symm

theorem owner_left (q : SignedThree) (e : Fin (ec q)) :
    sideOwner (F q) (wire q e)=left q (xcoord q e) := by
  by_cases is_old : e.val<2*total q.cnf
  · let p := Inverse.target (oldCoordinate q e.val is_old)
    have rr : (numbering q.cnf p).val=e.val/2 := by
      exact congrArg Fin.val ((numbering q.cnf).apply_symm_apply (oldCoordinate q e.val is_old).2)
    have loc := wire_fst_at q e (embedOld q p) ((old_rank q p).trans rr)
    by_cases b : e.val%2=0
    · have hb : (wire q e).2=false := by change decide (e.val%2=1)=false; simp [b]
      have hx : (xcoord q e).val=(copyId q p).val := by
        rw [xcoord,dif_pos is_old]
        change oldVal q e.val is_old=q.n+(numbering q.cnf p).val
        rw [oldVal,if_pos b,rr]
      rw [left_variable q (copyId q p) _ hx]
      simp [sideOwner,hb]
      exact (congrArg (owner (F q)) loc).trans (congrArg Prod.fst (old_literal q p))
    · have odd : e.val%2=1 := by have h:=Nat.mod_lt e.val (by decide : 0<2);omega
      have hb : (wire q e).2=true := by change decide (e.val%2=1)=true; simp [odd]
      have hx : (xcoord q e).val=K q+(oldIndex q p.1).val := by
        rw [xcoord,dif_pos is_old]
        change oldVal q e.val is_old=_
        simp [oldVal,b,oldIndex,p]
      rw [left_clause q (oldIndex q p.1) _ hx]
      simp [sideOwner,hb,loc,clauseEnd,embedOld]
  · let a := cycleAt q e is_old
    let k := (clone a).i
    let b : Fin 2 := ⟨(rel a/2)%2,Nat.mod_lt _ (by decide)⟩
    have off : rel a=e.val-2*total q.cnf := rfl
    have high : 2*total q.cnf≤e.val := Nat.le_of_not_lt is_old
    have splitE : 2*total q.cnf+rel a=e.val := by omega
    have rank : (numbering (F q) (embedCycle q k b)).val=e.val/2 := by
      rw [cycle_rank]
      change total q.cnf+2*(rel a/4)+(rel a/2)%2=e.val/2
      have hh := Nat.mod_add_div (rel a/2) 2
      have dd : rel a/2/2=rel a/4 := by rw [Nat.div_div_eq_div_mul]
      omega
    have loc := wire_fst_at q e (embedCycle q k b) rank
    have phases : rel a%2=e.val%2 := by omega
    by_cases low : e.val%2=0
    · have hb : (wire q e).2=false := by change decide (e.val%2=1)=false; simp [low]
      let v := if b.val=0 then k else step q k
      have hx : (xcoord q e).val=v.val := by
        rw [xcoord,dif_neg is_old]
        change cycleLeft a=v.val
        have lp : rel a%2=0 := phases.trans low
        unfold cycleLeft v
        rw [if_pos lp]
        by_cases hi : b.val=0
        · simp [b] at hi
          simp [b,hi,k,clone]
        · have hj : ¬(rel a/2)%2=0 := hi
          simp [b,hj,step,k,clone]
          rfl
      rw [left_variable q v _ hx]
      simp [sideOwner,hb]
      apply (congrArg (owner (F q)) loc).trans
      have bit := congrArg Prod.fst (cycle_literal q k b)
      by_cases hi : b.val=0 <;> simpa [v,hi] using bit
    · have odd : e.val%2=1 := by have h:=Nat.mod_lt e.val (by decide : 0<2);omega
      have hb : (wire q e).2=true := by change decide (e.val%2=1)=true; simp [odd]
      have hx : (xcoord q e).val=K q+(cycleIndex q k).val := by
        rw [xcoord,dif_neg is_old]
        change cycleLeft a=_
        have lb : ¬rel a%2=0 := by omega
        simp only [cycleLeft,if_neg lb,cycleIndex]
        change q.n+total q.cnf+q.cnf.length+ordinal a=K q+(q.cnf.length+k.val)
        rw [show k.val=ordinal a from rfl]
        unfold K
        omega
      rw [left_clause q (cycleIndex q k) _ hx]
      simp [sideOwner,hb,loc,clauseEnd,embedCycle]

theorem left_index (q : SignedThree) (i : Fin (vc q)) :
    i.val = match left q i with
      | .inl v=>v.val
      | .inr c=>K q+c.val := by
  cases e : left q i with
  | inl v =>
    have p := congrArg (left q).symm e
    rw [Equiv.symm_apply_apply] at p
    exact congrArg Fin.val p
  | inr c =>
    have p := congrArg (left q).symm e
    rw [Equiv.symm_apply_apply] at p
    exact congrArg Fin.val p

theorem right_zero (q : SignedThree) (i : Fin (hc q)) :
    right q i=Sum.inl () ↔ i.val=0 := by
  constructor
  · intro h
    have p := congrArg (right q).symm h
    rw [Equiv.symm_apply_apply] at p
    exact congrArg Fin.val p
  · intro h
    apply (right q).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Fin.ext h

#print axioms left_index
#print axioms right_zero
#print axioms owner_left
end Paper7.DiagonalCompose.ChronologicalWire

-- SECTION ChronologicalCanonicalLists

noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalWire
open DefinitionalCNF CNFCloning PermissionDiagonalOrder CNFPortNetwork SourceFormula
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open Paper7.DiagonalCompose.ChronologicalConcrete
open NativeDfsNetwork.PortWords NativePhysicalSlots

theorem wire_rev (q : SignedThree) (p : Position (F q)) (b : Bool) :
    ((wire q).symm (p,b)).val = 2*(numbering (F q) p).val+b.toNat := rfl

theorem owner_var_iff (q : SignedThree) (e : Fin (ec q)) (v : Carrier q) :
    xcoord q e=(left q).symm (.inl v) ↔
      (wire q e).2=false ∧ owner (F q) (wire q e).1=v := by
  rw [←(left q).apply_eq_iff_eq_symm_apply,←owner_left]
  cases hb : (wire q e).2 <;> simp [sideOwner,hb]

theorem owner_clause_iff (q : SignedThree) (e : Fin (ec q)) (c : Fin (F q).length) :
    xcoord q e=(left q).symm (.inr c) ↔
      (wire q e).2=true ∧ (wire q e).1.1=c := by
  rw [←(left q).apply_eq_iff_eq_symm_apply,←owner_left]
  cases hb : (wire q e).2 <;> simp [sideOwner,clauseEnd,hb]

def varEquiv (q : SignedThree) (v : Carrier q) :
    {e : Fin (ec q) // xcoord q e=(left q).symm (.inl v)} ≃
      {p : Position (F q) // owner (F q) p=v} where
  toFun e := ⟨(wire q e.val).1,((owner_var_iff q e.val v).mp e.property).2⟩
  invFun p := ⟨(wire q).symm (p.val,false),by
    apply (owner_var_iff q _ v).mpr
    rw [Equiv.apply_symm_apply]
    exact ⟨rfl,p.property⟩⟩
  left_inv e := by
    apply Subtype.ext
    change (wire q).symm ((wire q e.val).1,false)=e.val
    have h := ((owner_var_iff q e.val v).mp e.property).1
    rw [←h,Prod.eta,Equiv.symm_apply_apply]
  right_inv p := by
    apply Subtype.ext
    change (wire q ((wire q).symm (p.val,false))).1=p.val
    rw [Equiv.apply_symm_apply]

def varList (q : SignedThree) (v : Carrier q) :=
  slots (incidents (xcoord q) ((left q).symm (.inl v)))

def varPorts (q : SignedThree) (v : Carrier q) :
    Fin (varList q v).length ≃ {p : Position (F q) // owner (F q) p=v} :=
  (Equiv.ofBijective (edgeAt (xcoord q) ((left q).symm (.inl v)))
    ⟨(edge_strict _ _).injective,edge_onto _ _⟩).trans (varEquiv q v)

theorem vars_ordered (q : SignedThree) (v : Carrier q) (s : Fin (ec q) → Bool) :
    orderedPorts (xcoord q) ((left q).symm (.inl v)) s =
      List.ofFn (fun i=>s ((wire q).symm (((varPorts q v) i).val,false))) := by
  let x := xcoord q
  let j := (left q).symm (.inl v)
  change word x j s = _
  rw [transport x j x j id (fun _ _ h=>h) (fun a=>⟨a,rfl⟩) s]
  congr 1
  funext i
  apply congrArg s
  exact congrArg Subtype.val ((varEquiv q v).symm_apply_apply (edgeAt x j i)).symm

def clauseWire (q : SignedThree) (c : Fin (F q).length) (i : Fin (F q)[c].length) :
    Fin (ec q) := (wire q).symm (⟨c,i⟩,true)

theorem clauseWire_inc (q : SignedThree) (c : Fin (F q).length) :
    ∀e,e∈List.ofFn (clauseWire q c) ↔ xcoord q e=(left q).symm (.inr c) := by
  intro e
  rw [List.mem_ofFn,owner_clause_iff]
  constructor
  · rintro ⟨i,rfl⟩
    unfold clauseWire
    rw [Equiv.apply_symm_apply]
    exact ⟨rfl,rfl⟩
  · rintro ⟨sign,lit⟩
    rcases h : wire q e with ⟨p,b⟩
    rcases p with ⟨cc,j⟩
    have bc : b=true := by simpa only [h] using sign
    have hc : cc=c := by simpa only [h] using lit
    subst cc
    subst b
    exact ⟨j,(congrArg (wire q).symm h).symm.trans ((wire q).symm_apply_apply e)⟩

theorem clause_wire_mono (q : SignedThree) (c : Fin (F q).length) :
    StrictMono (clauseWire q c) := by
  intro i j lt_
  have order : i.val<j.val := lt_
  change (clauseWire q c i).val<(clauseWire q c j).val
  unfold clauseWire
  rw [wire_rev,wire_rev,PermissionExposedSourceOrdinal.position,PermissionExposedSourceOrdinal.position]
  change 2*(total ((F q).take c.val)+i.val)+1<2*(total ((F q).take c.val)+j.val)+1
  omega

theorem clauses_ordered (q : SignedThree) (c : Fin (F q).length) (s : Fin (ec q) → Bool) :
    orderedPorts (xcoord q) ((left q).symm (.inr c)) s =
      List.ofFn (fun i=>s ((wire q).symm (⟨c,i⟩,true))) := by
  change word (xcoord q) ((left q).symm (.inr c)) s = _
  rw [ChronologicalPorts.clause_ports _ _ _ (clauseWire_inc q c)
    (List.pairwise_ofFn.mpr (fun _ _ h=>clause_wire_mono q c h)),List.map_ofFn]
  rfl

theorem matrix_inc (q : SignedThree) (p : Position (F q)) (e : Fin (ec q)) :
    e∈[(wire q).symm (p,false),(wire q).symm (p,true)] ↔
      ycoord q e=(right q).symm (.inr p) := by
  rw [←(right q).apply_eq_iff_eq_symm_apply,←right_owner]
  simp only [Sum.inr.injEq,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h) <;> rw [h,Equiv.apply_symm_apply]
  · intro h
    have e' := (wire q).symm_apply_apply e
    cases hb : (wire q e).2
    · left
      rw [show (p,false)=wire q e from Prod.ext h.symm hb.symm,e']
    · right
      rw [show (p,true)=wire q e from Prod.ext h.symm hb.symm,e']

theorem matrix_ordered (q : SignedThree) (p : Position (F q)) (s : Fin (ec q) → Bool) :
    orderedPorts (ycoord q) ((right q).symm (.inr p)) s =
      [s ((wire q).symm (p,false)),s ((wire q).symm (p,true))] := by
  apply ChronologicalPorts.clause_ports _ _
    [(wire q).symm (p,false),(wire q).symm (p,true)] (matrix_inc q p)
  have ord : (wire q).symm (p,false) < (wire q).symm (p,true) := by
    change ((wire q).symm (p,false)).val<((wire q).symm (p,true)).val
    rw [wire_rev,wire_rev]
    simp
  simp [List.pairwise_cons,ord]

theorem isolate_ordered (q : SignedThree) (s : Fin (ec q) → Bool) :
    orderedPorts (ycoord q) ((right q).symm (.inl ())) s=[] := by
  apply ChronologicalPorts.clause_ports _ _ [] _ (by simp)
  intro e
  rw [←(right q).apply_eq_iff_eq_symm_apply,←right_owner]
  simp

def canonical (p0 H dt : Nat) (full : Bool) (q : SignedThree) :
    OrderedSemantics.CanonicalLists (F q) (graph p0 H dt full q) :=
  ⟨wire q,left q,right q,owner_left q,right_owner q,fun v=>(varList q v).length,
    varPorts q,(fun s v=>vars_ordered q v s),(fun s c=>clauses_ordered q c s),
    (fun s p=>matrix_ordered q p s),(fun s=>isolate_ordered q s)⟩

#print axioms canonical
end Paper7.DiagonalCompose.ChronologicalWire