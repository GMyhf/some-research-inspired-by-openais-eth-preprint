import Paper7.NativeDfsAddressGeometryRequest
import Paper7.NativeDfsAddressGeometryCount

/-! A retained point and the bare parent graph determine the entire
ordinary input file of the admissible-address traversal. -/
noncomputable section
namespace Paper7.NativeDfsSchedule.Point.Cursor
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeMesh
open NativeDfsBudget.Masked WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem original:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀E V H s δ j p (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X:Fin E→Bool)
    (t:Points (NativePrinted.exponent (s/δ).log2 j) (NativePrinted.levels (s/δ).log2 j)),
    0<δ→6≤(s/δ).log2→NativePrinted.leafThreshold s (s/δ).log2<E→
    (∀v,Fintype.card {i:Fin E//x i=v}≤degree s δ)→(∀v,Fintype.card {i:Fin E//y i=v}≤degree s δ)→
    let a:=NativePrinted.exponent (s/δ).log2 j;let n:=p+NativeBudget.extra E t-1;let tag:=graphTag x y a
    f (RawFamily.binarySource (by decide:8≤252) (dims E V H s δ j t.val.val p) (rawEdges x y Y X))=
      RawFamily.binarySource (by decide:5≤252) (Runtime.env_ tag (layer t) n E) []:=by
  obtain ⟨D,d,F,A,b,pre,form⟩:=survey
  obtain ⟨Q,h,J,G,c,run_,fields⟩:=measure
  obtain ⟨K,k,clock⟩:=NativeGraphProgram.composed pre run_
  refine ⟨call D d Q,Preparation.slot d h,J∘F,K,k,clock,?_⟩
  intro E V H s δ j p x y Y X t pos large active dl dr
  let a:=NativePrinted.exponent (s/δ).log2 j;let v:=dims E V H s δ j t.val.val p;let q:=envelope E V H p t
  have fit:δ≤s:=by by_contra no;rw [Nat.div_eq_of_lt (by omega:s<δ)] at large;change 6≤0 at large;omega
  have src:=form v x y Y X pos fit active (show 0<(s/δ).log2 by omega) t rfl
  obtain ⟨_,size_,_,_,_⟩:=packed x y s δ j pos large active dl dr
  have density:packets (graphTag x y a)≤3*E:=(Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans size_
  have grid:=active_grid s δ j E (by omega) active
  have w_:W a≤E+1:=by
    have hold:W a≤64^(2*a):=Nat.pow_le_pow_right (by decide:0<64) (by omega)
    exact (hold.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)).trans grid.2.1)).trans (Nat.le_succ _)
  exact (congrArg J src).trans (fields q x y Y X (layer t).isLt w_ density)

end Paper7.NativeDfsSchedule.Point.Cursor
#print axioms Paper7.NativeDfsSchedule.Point.Cursor.original
