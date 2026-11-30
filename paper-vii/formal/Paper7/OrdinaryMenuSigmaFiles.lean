import Paper7.OrdinaryMenuPublicRank
import Paper7.NativeValueChoiceBudgets
import Paper7.WordClassPhysicalLists

/-! Lexicographic names in a variable-length array. Forward addressing
sums the preceding sizes. Reverse addressing tests each actual pair and
retains its numerical row and offset, including in arrays with empty rows. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.SigmaFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open scoped BigOperators Classical
attribute [local irreducible] Prints Computes
variable {α:Type} (s:α→Files.Word) (n:α→ℕ) (d:(p:α)→Fin (n p)→ℕ)
abbrev Site:=At n
def site:=indexed s n
def dim (x:Site n):ℕ:=d x.1 x.2
abbrev Cell:=At (dim n d)
def cell:=indexed (site s n) (dim n d)
def pos(q:Cell n d):=finSigmaFinEquiv (n:=d q.1.1) ⟨q.1.2,q.2⟩
def len(p:α):=∑i,d p i
abbrev Key:=At (len n d)
def key_:=indexed s (len n d)
def unpack(q:Key n d):=(finSigmaFinEquiv (n:=d q.1)).symm q.2
variable (rows_:Num s n) (size_:Num (site s n) (dim n d))
include rows_ size_ in
theorem total:Num s (len n d):=ChoiceGrid.sum_file d rows_ size_
include size_ in
theorem address:Num (cell s n d) (fun q=>(pos n d q).val):=by
  let T:=cell s n d
  let q:=fun (v:Cell n d)=>v.1.2.val
  let D:=fun (v:Cell n d)(j:Fin (q v))=>d v.1.1 (j.castLE v.1.2.isLt.le)
  let J:=indexed T q
  let visit(v:At q):Site n:=⟨v.1.1.1,v.2.castLE v.1.1.2.isLt.le⟩
  have one:Num J (fun v=>D v.1 v.2):=(((copy J).first.first.first.both (copy J).second).then_ (size_.reindex visit))
  have prior:=ChoiceGrid.sum_file D (copy T).first.second one
  apply (Capped.totalize (plus prior.computes (copy T).second.computes)).congr
  intro v;apply congrArg Files.tally;exact (finSigmaFinEquiv_apply (n:=d v.1.1) ⟨v.1.2,v.2⟩).symm

def chosen (b:Bool) (q:Key n d):ℕ:=if b then (unpack n d q).1.val else (unpack n d q).2.val
theorem lookup (b:Bool)(q:Key n d):
    (∑i:Fin (n q.1),∑j:Fin (d q.1 i),if finSigmaFinEquiv (n:=d q.1) ⟨i,j⟩=q.2 then (if b then i.val else j.val) else 0)=chosen n d b q:=by
  let f:((i:Fin (n q.1))×Fin (d q.1 i))→ℕ:=fun z=>if finSigmaFinEquiv z=q.2 then (if b then z.1.val else z.2.val) else 0
  change (∑i,∑j,f ⟨i,j⟩)=_
  rw [←Fintype.sum_sigma']
  let k:=unpack n d q
  have h(z):f z=if k=z then (if b then z.1.val else z.2.val) else 0:=by
    unfold f;have e:finSigmaFinEquiv z=q.2↔k=z:=(Equiv.apply_eq_iff_eq_symm_apply _).trans eq_comm
    by_cases h₁ : finSigmaFinEquiv z=q.2
    · simp only [if_pos h₁, if_pos (e.mp h₁)]
    · simp only [if_neg h₁, if_neg (mt e.mpr h₁)]
  simp only [h,Finset.sum_ite_eq,Finset.mem_univ,if_true];rfl

include rows_ size_ in
theorem decode (b:Bool):Num (key_ s n d) (chosen n d b):=by
  let K:=key_ s n d
  let n':=fun q:Key n d=>n q.1
  let S:=indexed K n'
  let D:=fun q:At n'=>d q.1.1 q.2
  let T:=indexed S D
  let row(q:At n'):Site n:=⟨q.1.1,q.2⟩
  let entry(q:At D):Cell n d:=⟨row q.1,q.2⟩
  let t:=copy T
  let original:Prints T (fun q=>cell s n d (entry q)):=((t.first.first.first.both t.first.second).both t.second)
  let index:=original.then_ ((address s n d size_).reindex entry)
  let select:=if b then (fun q:At D=>q.1.2.val) else (fun q:At D=>q.2.val)
  have number:Num T select:=by cases b;exact t.second;exact t.first.second
  let test:=fun (p:At n')(i:Fin (D p))=>if finSigmaFinEquiv (n:=d p.1.1) ⟨p.2,i⟩=p.1.2 then (if b then p.2.val else i.val) else 0
  have single:Num T (fun q=>test q.1 q.2):=by
    apply (NativeDfsLeaf.MaskFile.choose (Capped.totalize (equals index.computes t.first.first.second.computes)) number (constant T [])).congr
    intro q
    let a:=finSigmaFinEquiv (n:=d q.1.1.1) ⟨q.1.2,q.2⟩
    change (if decide (a.val=q.1.1.2.val) then tally (select q) else [])=
      tally (if a=q.1.1.2 then (if b then q.1.2.val else q.2.val) else 0)
    by_cases e:a=q.1.1.2
    · have v:=congrArg Fin.val e
      simp only [if_pos e, v, decide_true, if_true]
      cases b <;> rfl
    · have v:=mt Fin.ext e
      simp only [if_neg e, v, decide_false]
      rfl
  have every:=ChoiceGrid.sum_file test (((copy S).first.first.both (copy S).second).then_ (size_.reindex row)) single
  exact (ChoiceGrid.sum_file (fun (q:Key n d) i=>∑j,test ⟨q,i⟩ j) ((copy K).first.then_ (rows_.reindex Sigma.fst)) every).congr
    (fun q=>congrArg Files.tally (lookup n d b q))
end Paper7.OrdinaryMenuPublic.SigmaFiles
#print axioms Paper7.OrdinaryMenuPublic.SigmaFiles.decode
