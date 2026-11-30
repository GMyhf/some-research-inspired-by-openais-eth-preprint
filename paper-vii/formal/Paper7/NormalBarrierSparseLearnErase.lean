import Paper7.NormalBarrierSparseLearnBranches

namespace Paper7.NormalBarrier.SparseLearner
open LowWeight LowWeight.Physical
open SparseRecognition (Support F)
open CircuitEncoding
theorem fold_same (a b:ℕ→Bool) (z:Bool) (n:ℕ) (agree_:∀i<n,a i=b i):
    SparseResidual.foldBits a z n=SparseResidual.foldBits b z n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [SparseResidual.foldBits,ih (fun i hi=>agree_ i (by omega)),agree_ n (by omega)]

theorem as_value (b c:Bool):SparseBudget.bitValue (b.xor c)=SparseBudget.bitValue b-SparseBudget.bitValue c:=by
  cases b <;>cases c <;>decide
theorem record_value (C:Circuit (Fin w)) (ts:List (Support w)) (A:Support w):
    SparseResidual.value C (atRow (ts++[A])) (ts++[A]).length=
      remove (SparseResidual.value C (atRow ts) ts.length) A 1:=by
  funext D
  let X:=Dᶜ
  let b:=fun i=>decide (atRow ts i⊆X);let b':=fun i=>decide (atRow (ts++[A]) i⊆X)
  let z:=C.eval (indicator X)
  have lower (i:ℕ) (hi:i<ts.length):b' i=b i:=by dsimp only [b',b,atRow];rw [List.getElem?_append_left hi]
  have last_:b' ts.length=decide (A⊆X):=by simp [b',atRow]
  change SparseBudget.bitValue (SparseResidual.foldBits b' z (ts++[A]).length)=
    SparseBudget.bitValue (SparseResidual.foldBits b z ts.length)-if Disjoint A D then 1 else 0
  rw [List.length_append,List.length_singleton,SparseResidual.foldBits,fold_same b' b z ts.length lower,last_,as_value]
  have iff_:A⊆X ↔ Disjoint A D:=Finset.subset_compl_iff_disjoint_right
  by_cases dis:Disjoint A D <;>simp [iff_,dis,SparseBudget.bitValue]

theorem original_value (C:Circuit (Fin w)) (D:Support w):
    SparseResidual.value C (atRow []) 0 D=SparseBudget.predicate C Dᶜ:=rfl

theorem probe_flag (C:Circuit (Fin w)) (t:ℕ) (s:Cursor w) (ph:s.phase=.probe) (z:s.Z=∅) (o:s.O=∅):
    flag ⟨w,C,SparsePhysical.radius w t,s⟩=NormalBarrier.test t (SparseResidual.value C (atRow s.terms) s.terms.length) ∅ ∅:=by
  simpa only [flag,testZ,radius,ph,reduceCtorEq,if_false,z,o] using
    SparseResidual.exact_test C (∅:Support w) ∅ s.terms.length t (atRow s.terms)

theorem pin_flag (C:Circuit (Fin w)) (t:ℕ) (s:Cursor w) (ph:s.phase=.pin) (j:Fin w) (idx:s.pos=j.val):
    flag ⟨w,C,SparsePhysical.radius w t,s⟩=NormalBarrier.test t (SparseResidual.value C (atRow s.terms) s.terms.length) (insert j s.Z) s.O:=by
  simpa only [flag,testZ,radius,ph,reduceCtorEq,if_false,if_true,idx,sets_true] using
    SparseResidual.exact_test C (insert j s.Z) s.O s.terms.length t (atRow s.terms)

theorem pinned_full (Z:Support w) (xs:List Bool):SparseResidual.ones Z Zᶜ xs=Zᶜ:=by
  ext i;simp only [SparseResidual.ones,NormalBarrier.pinned,Finset.mem_compl,Finset.mem_union,Finset.mem_sdiff]
  tauto

theorem confirmation (C:Circuit (Fin w)) (k:ℕ) (s:Cursor w) (ph:s.phase=.confirm) (o:s.O=s.Zᶜ):
    flag ⟨w,C,k,s⟩=decide (SparseResidual.value C (atRow s.terms) s.terms.length s.Z≠0):=by
  let f:=fun xs=>SparseResidual.residual C (atRow s.terms) s.terms.length (SparseResidual.ones s.Z s.Zᶜ xs)
  have any':(states w 0).any f=SparseResidual.residual C (atRow s.terms) s.terms.length s.Zᶜ:=by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨ys,_,h⟩;simpa only [f,pinned_full] using h
    · intro h;exact ⟨List.replicate w false,List.mem_of_getElem? (start w 0),by simpa only [f,pinned_full] using h⟩
  simpa only [flag,radius,testZ,SparseResidual.testValue,ph,reduceCtorEq,if_false,if_true,o,
    SparseResidual.value,SparseBudget.bit_read] using any'

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.record_value
#print axioms Paper7.NormalBarrier.SparseLearner.confirmation

