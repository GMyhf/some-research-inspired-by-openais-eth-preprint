import Paper7.DNNFOriginalPublicBagOrdinal

/-! Exact literal and polarity positions in the original flat source.
Each previous clause contributes its two list marks and all
self-delimited, fixed-width signed literals. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape OrdinaryFile.Writer

theorem series_offset (n : ℕ) (f : Fin n→List (Cell P)) (i : Fin n) :
    ∃pre post,series n f=pre++f i++post ∧
      pre.length=1+((List.ofFn (fun j=>(f j).length+1)).take i.val).sum:=by
  induction n with
  | zero=>exact i.elim0
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact ⟨[.inl true],series n (fun j=>f j.succ),rfl,by simp⟩
    · obtain ⟨p,q,eq,len⟩:=ih (fun i=>f i.succ) j
      refine ⟨.inl true::(f 0++p),q,by simp [series,eq,List.append_assoc],?_⟩
      simp only [List.length_cons,List.length_append,len,List.ofFn_succ,Fin.val_succ,List.take_succ_cons,List.sum_cons]
      omega

theorem uniform_size (n d : ℕ) (f : Fin n→List (Cell P)) (same : ∀j,(f j).length=d) :
    (series n f).length=1+n*(d+1):=by
  induction n with
  | zero=>simp [series]
  | succ n ih=>
    rw [series,List.length_cons,List.length_append,same,ih (fun i=>f i.succ) (fun i=>same i.succ),Nat.succ_mul]
    omega

def clauseWidths (a : ℕ) (F : CNF V):=F.map (fun c=>c.length*(a+2)+2)
def literalBase (a : ℕ) (s : Shape V) (F : CNF V) (r j : ℕ):=extent a s+1+((clauseWidths a F).take r).sum+2+j*(a+2)

theorem original_piece (a : ℕ) (s : Shape V) (F : CNF V) (r : Fin F.length) (i : Fin (F.get r).length) :
    ∃p q,cells s F a=p++word (SourcePin.literal r.val i.val)++(.inr (.polarity r.val i.val)::q) ∧ p.length=literalBase a s F r.val i.val:=by
  let field:=fun (r j : ℕ)=>word (SourcePin.literal (a:=a) r j)++[.inr (.polarity r j)]
  let line:=fun k : Fin F.length=>series (F.get k).length (fun j=>field k.val j.val)
  have each (r j : ℕ) : (field r j).length=a+1:=by simp [field,word]
  have rowsize (k : Fin F.length) : (line k).length=1+(F.get k).length*(a+2):=
    uniform_size _ (a+1) _ (fun j=>each k.val j.val)
  have rowWidths : List.ofFn (fun k=>(line k).length+1)=clauseWidths a F:=by
    apply List.ext_getElem
    · simp [clauseWidths]
    · intro j _ _;simp only [List.getElem_ofFn,clauseWidths,List.getElem_map,rowsize,List.get_eq_getElem];omega
  obtain ⟨p,q,outer,lp⟩:=series_offset F.length line r
  obtain ⟨u,z,inner,lu⟩:=series_offset (F.get r).length (fun j=>field r.val j.val) i
  change formulaCells a F=p++line r++q at outer
  change line r=u++field r.val i.val++z at inner
  rw [rowWidths] at lp
  have const_ : (List.ofFn (fun j : Fin (F.get r).length=>(field r.val j.val).length+1))=List.replicate (F.get r).length (a+2):=by simp only [each,List.ofFn_const]
  rw [const_] at lu
  simp only [List.take_replicate,List.sum_replicate_nat,Nat.min_eq_left i.isLt.le] at lu
  refine ⟨nodes a s SourcePin.bag++(.inl false::(p++u)),z++q,?_,?_⟩
  · simp only [cells,outer,inner,field,List.append_assoc,List.cons_append,List.nil_append]
  · simp only [List.length_append,List.length_cons,extent_eq,literalBase,lp,lu]
    omega

theorem original_bits {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (r : Fin F.length) (i : Fin (F.get r).length) :
    let a:=addressWidth m
    let d:=literalBase a s F r.val i.val
    let xs:=(sourceCodec (address m)).bits (s,F)
    d+a<xs.length ∧ (∀j : Fin a,input xs (d+j.val:ℕ)=addressBits ((F.get r).get i).1 j) ∧ input xs (d+a:ℕ)=((F.get r).get i).2:=by
  let a:=addressWidth m
  let d:=literalBase a s F r.val i.val
  let v:=sourcePins s F
  let key:=SourcePin.literal (a:=a) r.val i.val
  obtain ⟨p,q,src,len⟩:=original_piece a s F r i
  rw [←actual_file]
  dsimp only
  rw [src,←len]
  refine ⟨by simp [view,word];omega,?_,?_⟩
  · intro j
    exact (word_at v key p (.inr (.polarity r.val i.val)::q) j).trans (by simp [v,key,sourcePins])
  · let xs:=view v (p++word key++(.inr (.polarity r.val i.val)::q))
    have in_ : p.length+a<xs.length:=by simp [xs,view,word,key]
    have orig:=Flat.external_at xs.get ⟨p.length+a,in_⟩
    change input xs (p.length+a:ℕ)=xs[p.length+a] at orig
    rw [orig]
    simp [xs,view,List.getElem_append_right,word,key,v,sourcePins]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.original_bits
