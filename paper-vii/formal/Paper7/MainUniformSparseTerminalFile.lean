import Paper7.MainUniformSparseLiteralFile

/-! Physically compact the active clause representatives in increasing
numeric order, then print the tautological padding and the original
declared marker column. -/
noncomputable section
namespace Paper7.MainUniform.SparseTerminal.Leaf
open MainSparse SparseLogic SparseCodes SparseBits NativeDfsControl NativeDfsControl.Files Numbers SumDispatch CnfSource
variable {k:ℕ}
def file (p:Leaf k):Word:=pair (tally p.n) (pair (tally p.count) (pair (form k p.F.val) (List.ofFn p.marked)))
theorem nv:N (file (k:=k)) n:=(copy file).computes.first
theorem cap:N (file (k:=k)) count:=(copy file).computes.second.first
def bits (p:Leaf k):Word:=List.ofFn (activeMask (k:=k) p.F.val)
theorem active_:Computes (file (k:=k)) bits:=by
  have db:Matrix file Leaf.n k (fun p:Leaf k=>p.F.val):=fromTape (copy file).computes.second.second.first
  exact ClausePrefix.Raw.bitsFrom _ _ (rank_ k nv) (and_ (leaders k nv) db)
theorem count_:N (file (k:=k)) (fun p=>freq k p.F.val):=by
  let Q:=fun p:Leaf k=>capacity p.n k
  have q:=rank_ k (nv (k:=k))
  exact (FilterRank.all_prefix file Q (fun p=>activeMask p.F.val) Q q q active_).congr (fun p=>congrArg tally (FilterRank.entire _))
theorem field_:Computes (key (file (k:=k)) (n:=Leaf.count)) (fun z=>Input.clause (z.1.row z.2)):=by
  let row_:=key (file (k:=k)) (n:=Leaf.count)
  let b:=fun z:Item (Leaf.count (k:=k))=>decide (z.2.val<freq k z.1.F.val)
  have root:=SumDispatch.source (file (k:=k)) Leaf.count
  have ix:=ordinal (file (k:=k)) Leaf.count
  apply PermissionBridgeOrdinary.cases_file row_ _ b (lt_ ix (earlierN count_))
  · apply (constant _ (Input.clause ([(⟨0,by decide⟩,false),(⟨0,by decide⟩,true)]:DefinitionalCNF.Clause (Fin 1)))).computes.congr
    intro z;change _=Input.clause (z.val.1.row z.val.2);rw [row,dif_neg (of_decide_eq_false z.property)];rfl
  · let X:={z:Item (Leaf.count (k:=k))//b z=true}
    let f:=fun x:X=>x.val.1;let i:=fun x:X=>(⟨x.val.2.val,of_decide_eq_true x.property⟩:Fin (freq k (f x).F.val))
    let ctx:=row_∘(Subtype.val (p:=fun z=>b z=true))
    have old:Computes ctx (file∘f):=root.reindex Subtype.val
    have vv:N ctx (fun x=>(f x).n):=old.then_ (nv.reindex f)
    have ordinal_:N ctx (fun x=>((selected (f x).F.val (i x))).val):=FilterRank.select_ ctx (fun x=>capacity (f x).n k)
      (fun x=>activeMask (f x).F.val) i (rank_ k vv) (ix.reindex Subtype.val) (old.then_ (active_.reindex f))
    apply (printed vv (fun x=>selected (f x).F.val (i x)) ordinal_).congr
    intro x;change _=Input.clause (x.val.1.row x.val.2);rw [row,dif_pos (of_decide_eq_true x.property)]
theorem prepared:Computes (file (k:=k)) (Input.file∘cnf):=by
  have rows:=Records.table file (Leaf.count (k:=k)) (fun p i=>Input.clause (p.row i)) cap field_
  have head_:=nv.both (cap.both ((const (file (k:=k)) k).both (constant file []).computes))
  apply (head_.both (rows.both (copy file).computes.second.second.second)).congr;intro p
  unfold Function.comp Input.file Input.dims;rw [count_eq]
  change pair _ (pair (Records.serial (List.ofFn (fun i=>Input.clause (p.row i)))) _)=pair _ (pair (Records.serial ((List.ofFn p.row).map Input.clause)) _)
  rw [List.map_ofFn];rfl

def physicalSize (k n count:ℕ):ℕ:=n+13*(count*k)+3*count+4
theorem size_eq (p:Leaf k):p.cnf.physical.V=physicalSize k p.n p.count:=by rw [p.cnf.physicalSize.1,p.count_eq];rfl
end Paper7.MainUniform.SparseTerminal.Leaf
#print axioms Paper7.MainUniform.SparseTerminal.Leaf.prepared
