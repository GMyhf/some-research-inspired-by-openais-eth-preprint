import Paper7.MainUniformSparseQueue
import Paper7.MainUniformFixedDensity

/-! Every terminal mask is converted back to a ragged marked CNF with a
common number of rows. Unused rows are tautologies on one declared variable,
so all leaves share the same jet order and rational coefficient width. -/
noncomputable section
namespace Paper7.MainUniform.SparseTerminal
open MainSparse SparseCodes SparseLogic SparseQueue CnfSource DefinitionalCNF
open scoped BigOperators
def option {n:ℕ} (d:Fin (n*2+1)):Option (Lit (Fin n)):=if h:d.val<n*2 then some ((names n).symm ⟨d.val,h⟩) else none
def literals {n k:ℕ} (i:Code n k):List (Lit (Fin n)):=(List.ofFn (fun v=>option (digit i v))).filterMap id
theorem option_eq {n:ℕ} (d:Fin (n*2+1)) (l:Lit (Fin n)):option d=some l↔d=(names n l).castSucc:=by
  unfold option;split
  next h=>
    simp only [Option.some.injEq,Equiv.symm_apply_eq];constructor
    · intro e;exact Fin.ext (congrArg (fun j:Fin (n*2)=>j.val) e)
    · intro e;exact Fin.ext (congrArg (fun j:Fin (n*2+1)=>j.val) e)
  next h=>
    refine ⟨nofun,fun e=>False.elim (h (show d.val<n*2 from e ▸ (names n l).isLt))⟩
theorem literals_set {n k:ℕ} (i:Code n k):(literals i).toFinset=clause i:=by
  ext l;simp only [literals,List.mem_toFinset,List.mem_filterMap,List.mem_ofFn,mem,id_eq,exists_exists_eq_and,option_eq]
theorem narrow_ {n k:ℕ} (i:Code n k):(literals i).length≤k:=by
  simpa only [literals,List.length_ofFn] using (List.length_filterMap_le (f:=id) (l:=List.ofFn (fun v=>option (digit i v))))
def activeMask {n k:ℕ} (F:Form (Fin n)) (i:Code n k):Bool:=truth (active F i)
def freq {n:ℕ} (k:ℕ) (F:Form (Fin n)):ℕ:=(FilterRank.active (activeMask (k:=k) F)).card
theorem freq_eq {n k:ℕ} (F:Bounded n k):freq k F.val=F.val.card:=by
  have eq_:=number F.val F.property (fun _=>True)
  have same:FilterRank.active (activeMask (k:=k) F.val)=Finset.univ.filter (fun i:Code n k=>active F.val i∧True):=by
    ext i;simp [FilterRank.active,activeMask]
  rw [freq,same,eq_,Finset.filter_true]
def selected {n k:ℕ} (F:Form (Fin n)) (j:Fin (freq k F)):Code n k:=FilterRank.select (activeMask F) j
theorem selected_mem {n k:ℕ} (F:Form (Fin n)) (j:Fin (freq k F)):clause (selected F j)∈F:=by
  have h:=(FilterRank.hits (activeMask F) j (selected F j)).mpr rfl
  exact (yes.mp h.1).2
theorem selected_onto {n k:ℕ} (F:Bounded n k) {C:Cl (Fin n)} (mem_:C∈F.val):∃j:Fin (freq k F.val),clause (selected F.val j)=C:=by
  obtain ⟨i,first_,e⟩:=representative C (F.property C mem_)
  have on_:activeMask F.val i=true:=yes.mpr ⟨first_,e ▸ mem_⟩
  let u:FilterRank.active (activeMask F.val):=⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,on_⟩⟩
  let j:=FilterRank.ordinal (activeMask F.val) u
  refine ⟨j,?_⟩;change clause (((FilterRank.ordinal (activeMask F.val)).symm ((FilterRank.ordinal (activeMask F.val)) u)).val)=C
  rw [Equiv.symm_apply_apply];exact e
structure Leaf (k:ℕ) where
  n : ℕ
  np : 0<n
  k2 : 2≤k
  F : Bounded n k
  count : ℕ
  fits : freq k F.val≤count
  marked : Fin n→Bool
namespace Leaf
def pad (p:Leaf k):Clause (Fin p.n):=[(⟨0,p.np⟩,false),(⟨0,p.np⟩,true)]
def row (p:Leaf k) (j:Fin p.count):Clause (Fin p.n):=if h:j.val<freq k p.F.val then literals (selected p.F.val ⟨j.val,h⟩) else p.pad
def cnf (p:Leaf k):Input:=
  ⟨p.n,k,List.ofFn p.row,p.marked,Nat.zero_lt_two.trans_le p.k2,by
    intro l h;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h;unfold row;split
    · exact narrow_ _
    · exact p.k2⟩
theorem count_eq (p:Leaf k):p.cnf.c=p.count:=List.length_ofFn
theorem pad_good (p:Leaf k) (x:Fin p.n→Bool):clauseValue x p.pad=true:=by
  cases h:x ⟨0,p.np⟩ <;>simp [pad,clauseValue,literalValue,h]
theorem good {n:ℕ} (x:Fin n→Bool) (l:Clause (Fin n)):clauseValue x l=true↔sat x l.toFinset:=by
  change l.any (literalValue x)=true↔_
  simp only [List.any_eq_true,sat,List.mem_toFinset]
  apply exists_congr;intro a;apply and_congr_right;intro _;rcases a with ⟨i,b⟩
  cases b <;>cases h:x i <;>simp [literalValue,h]
theorem models_ (p:Leaf k) (x:Fin p.n→Bool):Holds p.cnf.formula x↔models p.F.val x:=by
  constructor
  · intro all_ C hit;obtain ⟨j,e⟩:=selected_onto p.F hit
    let i:Fin p.count:=⟨j.val,j.isLt.trans_le p.fits⟩
    have h:=all_ (p.row i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have e':(p.row i).toFinset=C:=by rw [row,dif_pos j.isLt,literals_set];exact e
    exact e' ▸ (good x _).mp h
  · intro m l h;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h
    unfold row;split
    next live=>apply (good x _).mpr;rw [literals_set];exact m _ (selected_mem p.F.val _)
    next=>exact p.pad_good x
theorem value {T:Type} [CommSemiring T] (p:Leaf k) (w:ℕ→T):p.cnf.polynomial w=
    weight p.F.val (fun x=>∏v,if p.marked v then w (p.cnf.wire v (x v)).val else 1):=by
  classical
  unfold Input.polynomial weight
  simp_rw [←propext (p.models_ _)]
  rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ];rfl
end Leaf
end Paper7.MainUniform.SparseTerminal
#print axioms Paper7.MainUniform.SparseTerminal.Leaf.models_
#print axioms Paper7.MainUniform.SparseTerminal.Leaf.value
