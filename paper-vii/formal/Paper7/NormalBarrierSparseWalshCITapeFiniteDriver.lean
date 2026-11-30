import Paper7.NormalBarrierSparseWalshCITapeDuplexTrace
import Paper7.MainUniformMeasurementEncoding

/-! Any fixed finite transition table on distinct short binary state
codes compiles to an ordinary machine by an explicit finite list of
binary word comparisons. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.FiniteDriver
open NativeDfsControl NativeDfsControl.Files MainUniform
theorem table {α:Type} [Finite α] (src out:α→Word) (uniq:Function.Injective src):
    Computes src out := by
  classical
  letI:=Fintype.ofFinite α
  have search (as_:List α):∃f:α→Word,Computes src f ∧ ∀a∈as_,f a=out a:=by
    induction as_ with
    | nil=>exact ⟨_,(constant src []).computes,by simp⟩
    | cons a as_ ih=>
      obtain ⟨f,run,find⟩:=ih
      let g:=fun x=>if src x=src a then out a else f x
      have test:=MeasurementVector.equal_ (copy src).computes (constant src (src a)).computes
      refine ⟨g,(Loops.choose test (constant src (out a)).computes run).congr (by intro x;simp [g]),?_⟩
      intro x mem
      by_cases eq_:src x=src a
      · simp [g,uniq eq_]
      · have xv:x≠a:=fun e=>eq_ (congrArg src e)
        exact (if_neg eq_).trans (find x ((List.mem_cons.mp mem).resolve_left xv))
  obtain ⟨f,run,good⟩:=search (Finset.univ:Finset α).toList
  exact run.congr (fun x=>good x (by simp))

instance {S:Type} [Finite S]:Finite (Duplex.Query S):=Finite.of_injective
  (fun q:Duplex.Query S=>(q.state,q.live,q.bit,q.previous,q.last)) (by
    rintro ⟨s,l,b,p,r⟩ ⟨t,m,c,q,u⟩ h
    simpa using h)
theorem realized {S:Type} [Finite S] (p:Duplex.Program S) (uniq:Function.Injective p.code):
    Duplex.Realized p := by
  apply table; rintro ⟨s,l,b,q,r⟩ ⟨t,m,c,v,u⟩ eq_
  simp only [Duplex.Query.input,List.cons.injEq,true_and] at eq_
  obtain ⟨rfl,rfl,rfl,rfl,h⟩:=eq_
  exact (congrArg (fun z=>Duplex.Query.mk z l b q r) (uniq h))

end Paper7.NormalBarrier.SparseWalshCI.FiniteDriver
#print axioms Paper7.NormalBarrier.SparseWalshCI.FiniteDriver.realized

