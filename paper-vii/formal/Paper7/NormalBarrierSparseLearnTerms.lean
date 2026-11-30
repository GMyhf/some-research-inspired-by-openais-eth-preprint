import Paper7.NormalBarrierSparseLearnCoordinates
import Paper7.NormalBarrierCounting

namespace Paper7.NormalBarrier.SparseLearner
open LowWeight LowWeight.Physical
open SparseRecognition (Support F)
open CircuitEncoding
def sourceTerms (C:Circuit (Fin w)):=supportOf (anf (SparseBudget.predicate C))
def function (C:Circuit (Fin w)) (s:Cursor w):Support w→F:=SparseResidual.value C (atRow s.terms) s.terms.length

structure Ledger (C:Circuit (Fin w)) (t:ℕ) (T:Finset (Support w)) (s:Cursor w) (R:Finset (Support w)):Prop where
  source:function C s=binaryValue R
  cap:R.card≤t
  steps:R.card≤s.fuel
  unique:s.terms.Nodup
  separate:Disjoint s.terms.toFinset R
  complete:s.terms.toFinset∪R=T

theorem one_if (z:F) (nonzero:z≠0):z=1:=by fin_cases z <;>first|rfl|exact (nonzero rfl).elim

theorem source_value (C:Circuit (Fin w)) (D:Support w):
    SparseBudget.predicate C Dᶜ=binaryValue (sourceTerms C) D:=by
  let f:=SparseBudget.predicate C;let T:=sourceTerms C
  have nz (A:Support w) (h:A∈T):anf f A=1:=one_if _ (Finset.mem_filter.mp h).2
  rw [←SparseRecognition.moment_canonical (SparseBudget.predicate C)]
  change (∑A∈T,if Disjoint A D then anf f A else 0)=∑A∈T,if Disjoint A D then (1:F) else 0
  exact Finset.sum_congr rfl (fun A ha=>by rw [nz A ha])

theorem start_book (C:Circuit (Fin w)) (t:ℕ) (cap:(sourceTerms C).card≤t):
    Ledger C t (sourceTerms C) (firstCursor w t) (sourceTerms C):=
  ⟨funext fun D=>source_value C D,cap,cap,by simp [firstCursor,fresh],by simp [firstCursor,fresh],by simp [firstCursor,fresh]⟩

theorem same_book {C:Circuit (Fin w)} {s u:Cursor w} (L:Ledger C t T s R) (fuel:u.fuel=s.fuel) (terms:u.terms=s.terms):
    Ledger C t T u R:=by
  have eq:function C u=function C s:=by simp only [function,terms]
  exact ⟨eq.trans L.source,L.cap,fuel ▸ L.steps,terms ▸ L.unique,terms ▸ L.separate,terms ▸ L.complete⟩

theorem erase_book {C:Circuit (Fin w)} {s:Cursor w} (L:Ledger C t T s R) (found_:s.O∈R):
    Ledger C t T (fresh w (s.fuel-1) (reported s)) (R.erase s.O):=by
  let p:=reported s
  have fresh_:s.O∉s.terms:=fun ha=>Finset.disjoint_left.mp L.separate (List.mem_toFinset.mpr ha) found_
  have nd:p.Nodup:=by
    change (s.terms++[s.O]).Nodup;rw [List.nodup_append_comm];simpa using And.intro fresh_ L.unique
  have new_:p.toFinset=insert s.O s.terms.toFinset:=by ext A;simp [p,reported]
  have source:function C (fresh w (s.fuel-1) p)=binaryValue (R.erase s.O):=by
    change SparseResidual.value C (atRow (s.terms++[s.O])) (s.terms++[s.O]).length=_
    rw [record_value];change remove (function C s) s.O 1=_;rw [L.source];exact remove_eval R (fun _=>1) found_
  have dis:Disjoint p.toFinset (R.erase s.O):=by
    rw [new_,Finset.disjoint_insert_left]
    exact ⟨Finset.notMem_erase _ _,Finset.disjoint_left.mpr (fun _ a b=>Finset.disjoint_left.mp L.separate a (Finset.mem_erase.mp b).2)⟩
  have cover:p.toFinset∪R.erase s.O=T:=by
    rw [new_,←L.complete];ext A;by_cases eq:A=s.O <;>simp [eq,Finset.mem_erase,found_]
  refine ⟨source,(Finset.card_le_card (Finset.erase_subset ..)).trans L.cap,?_,nd,dis,cover⟩
  change (R.erase s.O).card≤s.fuel-1
  rw [Finset.card_erase_of_mem found_];exact Nat.sub_le_sub_right L.steps 1

theorem finished {C:Circuit (Fin w)} {s:Cursor w} (L:Ledger C t T s R) (empty:R=∅):
    s.terms.Nodup ∧ s.terms.toFinset=T:=⟨L.unique,by simpa only [empty,Finset.union_empty] using L.complete⟩

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.start_book
#print axioms Paper7.NormalBarrier.SparseLearner.erase_book

