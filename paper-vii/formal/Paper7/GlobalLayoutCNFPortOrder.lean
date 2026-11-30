import Paper7.GlobalLayoutCNFPortNames

/-! A signed OR sees its actual port word in the physical clause order,
even when the same variable appears repeatedly. The association is
proved from the list of named half-edges emitted by the compiler. -/
noncomputable section
namespace Paper7.GlobalLayout.CNFGraph
open CNFPorts CNFCloning SourceFormula PermissionDiagonalOrder NativeDfsNetwork.PortWords NativePhysicalSlots
open scoped Classical

theorem pickBlock {A B:Type} [DecidableEq A] (a:A) (f:A→List B) (xs:List A) (nd:xs.Nodup):
    xs.flatMap (fun i=>if i=a then f i else [])=if a∈xs then f a else []:=by
  induction xs with
  | nil=>simp
  | cons j xs ih=>
    obtain ⟨absent,rest⟩:=List.nodup_cons.mp nd
    by_cases same:j=a
    · subst j;simp [ih rest,absent]
    · simp [ih rest,same,Ne.symm same]

def clauseEdges (p:Form) (c:Fin p.val.m):List (E p):=List.ofFn (fun j:Fin (p.val.F[c].length)=>(⟨c,j⟩,true))
theorem atClause (p:Form) (c:Fin p.val.m):
    (occurrences p).filter (fun e=>decide (sideOwner p.val.F e=.inr c))=clauseEdges p c:=by
  let per (a:Fin p.val.m) (j:Fin (p.val.F[a].length)):List (E p):=[(⟨a,j⟩,false),(⟨a,j⟩,true)]
  let test:=fun e:E p=>decide (sideOwner p.val.F e=.inr c)
  have leaf (a:Fin p.val.m) (j:Fin (p.val.F[a].length)):
      (per a j).filter test=if a=c then [(⟨a,j⟩,true)] else []:=by
    by_cases h:a=c <;>simp [per,test,sideOwner,CNFPortNetwork.clauseEnd,h]
  have row_ (a:Fin p.val.m):((List.finRange (p.val.F[a].length)).flatMap (per a)).filter test=
      if a=c then clauseEdges p a else []:=by
    rw [List.filter_flatMap];simp_rw [leaf]
    by_cases h:a=c
    · simp only [if_pos h,←List.map_eq_flatMap,clauseEdges,List.ofFn_eq_map]
    · simp [h]
  change ((List.finRange p.val.m).flatMap (fun a=>(List.finRange _).flatMap (per a))).filter test=_
  rw [List.filter_flatMap];simp_rw [row_]
  rw [pickBlock _ _ _ (List.nodup_finRange _)];simp

theorem physicalWords (p:Form) {V:ℕ} (f:E p→Fin V) (v:Fin V) (σ:Fin (all_ p)→Bool):
    word (f∘edge p) v σ=((occurrences p).filter (fun e=>decide (f e=v))).map (σ∘(named p).symm):=by
  have ids:(List.finRange (all_ p)).map (edge p)=occurrences p:=
    (List.ofFn_eq_map (f:=edge p)).symm.trans (List.ofFn_get (occurrences p))
  rw [←ids,List.filter_map,List.map_map]
  unfold word slots incidents
  congr 1
  exact (funext (fun i=>congrArg σ ((named p).symm_apply_apply i))).symm

theorem clauseWord (p:Form) (c:Fin p.val.m) (σ:Fin (all_ p)→Bool):
    word (vertex p∘edge p) (rowId p (.inr c)) σ=List.ofFn (fun j:Fin (p.val.F[c].length)=>σ ((named p).symm (⟨c,j⟩,true))):=by
  rw [physicalWords]
  have eq:(fun e:E p=>decide (vertex p e=rowId p (.inr c)))=(fun e=>decide (sideOwner p.val.F e=.inr c)):=by
    funext e;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];exact finSumFinEquiv.injective.eq_iff
  rw [eq,atClause,clauseEdges,List.map_ofFn];rfl

theorem allBits {E V:ℕ} (f:Fin E→Fin V) (v:Fin V) (σ:Fin E→Bool) (b:Bool):
    word f v σ=List.replicate (word f v σ).length b ↔ ∀i,f i=v→σ i=b:=by
  unfold word;rw [List.length_map,List.map_eq_replicate_iff]
  simp only [member,incidents,decide_eq_true_eq]

theorem degreeWord {E V:ℕ} (f:Fin E→Fin V) (v:Fin V):
    (slots (incidents f v)).length=Fintype.card {i:Fin E//f i=v}:=by
  let e:=Equiv.ofBijective (edgeAt f v) ⟨(edge_strict f v).injective,edge_onto f v⟩
  simpa only [Fintype.card_fin] using Fintype.card_congr e
end Paper7.GlobalLayout.CNFGraph
#print axioms Paper7.GlobalLayout.CNFGraph.clauseWord
#print axioms Paper7.GlobalLayout.CNFGraph.allBits
