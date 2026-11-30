import Paper7.NativeDfsDirectoryOriginal

noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.File
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphCounter NativeBinary NativeDfsNetwork.Scan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsSchedule

theorem sizes (E V B s δ j:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B) (dp:0<δ) (large:6≤(s/δ).log2)
    (active:NativePrinted.leafThreshold s (s/δ).log2<E)
    (dl:∀v,Fintype.card {i:Fin E//x i=v}≤degree s δ) (dr:∀v,Fintype.card {i:Fin E//y i=v}≤degree s δ):
    let a:=NativePrinted.exponent (s/δ).log2 j;let nx:=NativePrinted.exponent (s/δ).log2 (j+1)
    W a≤E+1 ∧ packets (graphTag x y a)≤3*E ∧ nx≤E:=by
  let a:=NativePrinted.exponent (s/δ).log2 j;let nx:=NativePrinted.exponent (s/δ).log2 (j+1)
  obtain ⟨_,size,_,_,_⟩:=packed x y s δ j dp large active dl dr
  have first_:=active_grid s δ j E (by omega) active
  have later:=active_grid s δ (j+1) E (by omega) active
  have w:W a≤64^(2*a):=Nat.pow_le_pow_right (by decide:0<64) (by omega)
  exact ⟨(w.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)).trans first_.2.1)).trans (Nat.le_succ E),
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans size,(Nat.lt_two_pow_self (n:=nx)).le.trans later.2.2⟩

theorem scheduled:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀E V H s δ j (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X:Fin E→Bool)
    (d:Fin (NativePrinted.exponent (s/δ).log2 j)) (g:Fin 64),0<δ→6≤(s/δ).log2→NativePrinted.leafThreshold s (s/δ).log2<E→
    (∀v,Fintype.card {i:Fin E//x i=v}≤degree s δ)→(∀v,Fintype.card {i:Fin E//y i=v}≤degree s δ)→
    Fields.bits (f (RawFamily.binarySource (by decide:8≤252) (dims E V H s δ j d.val g.val) (rawEdges x y Y X)))=
      nameFile x y d g (NativePrinted.exponent (s/δ).log2 (j+1)):=by
  obtain ⟨D,p,F,C,e,setup,writes⟩:=physical (by decide:8≤252) computed request sourceBudget lastRow
  obtain ⟨Q,q,J,A,b,child,write⟩:=raw
  obtain ⟨T,t,clock⟩:=NativeGraphProgram.composed setup child
  refine ⟨call D p Q,Preparation.slot p q,J∘F,T,t,clock,?_⟩
  intro E V H s δ j x y Y X d g pos large active dl dr
  let v:=dims E V H s δ j d.val g.val
  have fit:δ≤s:=by by_contra h;rw [Nat.div_eq_of_lt (by omega:s<δ)] at large;change 6≤0 at large;omega
  have first_:=writes v (rawEdges x y Y X) ((Nat.zero_le _).trans_lt (enough v 3))
  have full:=first_.trans (NativeDfsSchedule.bytes v x y Y X pos fit)
  have req:F (RawFamily.binarySource (by decide) v (rawEdges x y Y X))=
      RawFamily.binarySource (by decide:14≤252) (Scan.parentDims E V H (NativePrinted.exponent (s/δ).log2 j)
        d.val g.val (NativePrinted.exponent (s/δ).log2 (j+1))) (rawEdges x y Y X):=
    (Fields.word_bits _).symm.trans ((congrArg Fields.word full).trans (Fields.word_bits _))
  obtain ⟨w,pks,nx⟩:=sizes E V H s δ j x y pos large active dl dr
  change Fields.bits (J (F _))=_
  rw [req];exact write _ _ _ _ x y Y X d g _ w pks nx

theorem original:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀E V H s δ j (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X:Fin E→Bool)
    (t:NativeMesh.Points (NativePrinted.exponent (s/δ).log2 j) (NativePrinted.levels (s/δ).log2 j)) (g:Fin 64),
    0<δ→6≤(s/δ).log2→NativePrinted.leafThreshold s (s/δ).log2<E→
    (∀v,Fintype.card {i:Fin E//x i=v}≤degree s δ)→(∀v,Fintype.card {i:Fin E//y i=v}≤degree s δ)→
    Fields.bits (f (RawFamily.binarySource (by decide:8≤252) (dims E V H s δ j t.val.val g.val) (rawEdges x y Y X)))=
      nameFile x y (Point.layer t) g (NativePrinted.exponent (s/δ).log2 (j+1)):=by
  obtain ⟨D,p,F,C,e,setup,writes⟩:=Point.graph_request
  obtain ⟨Q,q,J,A,b,child,write⟩:=scheduled
  obtain ⟨K,k,clock⟩:=NativeGraphProgram.composed setup child
  refine ⟨call D p Q,Preparation.slot p q,J∘F,K,k,clock,?_⟩
  intro E V H s δ j x y Y X t g pos large active dl dr
  let v:=dims E V H s δ j t.val.val g.val
  have fit:δ≤s:=by by_contra h;rw [Nat.div_eq_of_lt (by omega:s<δ)] at large;change 6≤0 at large;omega
  have req:=writes v x y Y X pos fit active (show 0<(s/δ).log2 by omega) t rfl
  change Fields.bits (J (F _))=_
  rw [req];exact write _ _ _ _ _ _ x y Y X (Point.layer t) g pos large active dl dr
end Paper7.NativeDfsNetwork.Directory.File
#print axioms Paper7.NativeDfsNetwork.Directory.File.original
