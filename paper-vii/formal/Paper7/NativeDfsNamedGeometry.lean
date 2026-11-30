import Paper7.NativeDfsNamedBundle
import Paper7.NativeDfsDirectorySchedule

/-! Generate the measured geometry and link file from the original
compact endpoint records and retained slot on one standard machine. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.File.Named
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphCounter NativeBinary NativeGraphQuery NativeDfsNetwork.Scan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsSchedule

theorem measured_raw:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^b) ∧
    ∀E V B a (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool) (d:Fin a) (g:Fin 64) (next:ℕ),
    W a≤E+1→packets (graphTag x y a)≤3*E→next≤E→
    Fields.bits (f (RawFamily.binarySource (by decide:14≤252) (parentDims E V B a d.val g.val next) (rawEdges x y Y X)))=
      data x y d g next:=by
  obtain ⟨D,o,f,A,b,survey,done_⟩:=measure_file
  obtain ⟨M,m,q,C,t,writer,writes⟩:=physical (by decide:19≤252) build (NativeGraphEmbed.place program args10 base smallLimit) smallLimit finish
  obtain ⟨K,c,clock⟩:=NativeGraphProgram.composed survey writer
  refine ⟨call D o M,Preparation.slot o m,q∘f,K,c,clock,?_⟩
  intro E V B a x y Y X d g next we density bounded
  let src:=parentDims E V B a d.val g.val next
  let xs:=rawEdges x y Y X;let v:=observed src;let t:=coord E V B a d.val g.val next
  have keys:Family.Window.args args10 v=t:=arg_values src
  have UV:Scan.limit.eval t=sum_ E V B a:=by simp only [Scan.limit,t,coord,Term.lifted];exact budget_ ..
  have sz:smallLimit.eval v=Scan.limit.eval t:=(Family.Window.term_value ..).trans (congrArg (Scan.limit.eval ·) keys)
  have pos:0<smallLimit.eval v:=by rw [sz,UV];unfold sum_;omega
  have first_:f (RawFamily.binarySource (by decide) src xs)=measured src xs:=done_ src xs we d.isLt.le
  have printed:=writes v (pre src xs) pos
  have mid:=relocated program src x y Y X
  have result:=written_ x y Y X d g next we density bounded
  change Fields.bits (q (f _))=_
  rw [first_];exact printed.trans (mid.trans result)

theorem measured_schedule:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀E V H s δ j (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X:Fin E→Bool)
    (d:Fin (NativePrinted.exponent (s/δ).log2 j)) (g:Fin 64),0<δ→6≤(s/δ).log2→NativePrinted.leafThreshold s (s/δ).log2<E→
    (∀v,Fintype.card {i:Fin E//x i=v}≤degree s δ)→(∀v,Fintype.card {i:Fin E//y i=v}≤degree s δ)→
    Fields.bits (f (RawFamily.binarySource (by decide:8≤252) (dims E V H s δ j d.val g.val) (rawEdges x y Y X)))=
      data x y d g (NativePrinted.exponent (s/δ).log2 (j+1)):=by
  obtain ⟨D,p,F,C,e,setup,writes⟩:=physical (by decide:8≤252) computed request sourceBudget lastRow
  obtain ⟨Q,q,J,A,b,child,write⟩:=measured_raw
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

theorem ordinary:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀E V H s δ j (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X:Fin E→Bool)
    (t:NativeMesh.Points (NativePrinted.exponent (s/δ).log2 j) (NativePrinted.levels (s/δ).log2 j)) (g:Fin 64),
    0<δ→6≤(s/δ).log2→NativePrinted.leafThreshold s (s/δ).log2<E→
    (∀v,Fintype.card {i:Fin E//x i=v}≤degree s δ)→(∀v,Fintype.card {i:Fin E//y i=v}≤degree s δ)→
    Fields.bits (f (RawFamily.binarySource (by decide:8≤252) (dims E V H s δ j t.val.val g.val) (rawEdges x y Y X)))=
      data x y (Point.layer t) g (NativePrinted.exponent (s/δ).log2 (j+1)):=by
  obtain ⟨D,p,F,C,e,setup,writes⟩:=Point.graph_request
  obtain ⟨Q,q,J,A,b,child,write⟩:=measured_schedule
  obtain ⟨K,k,clock⟩:=NativeGraphProgram.composed setup child
  refine ⟨call D p Q,Preparation.slot p q,J∘F,K,k,clock,?_⟩
  intro E V H s δ j x y Y X t g pos large active dl dr
  let v:=dims E V H s δ j t.val.val g.val
  have fit:δ≤s:=by by_contra h;rw [Nat.div_eq_of_lt (by omega:s<δ)] at large;change 6≤0 at large;omega
  have req:=writes v x y Y X pos fit active (show 0<(s/δ).log2 by omega) t rfl
  change Fields.bits (J (F _))=_
  rw [req];exact write _ _ _ _ _ _ x y Y X (Point.layer t) g pos large active dl dr
end Paper7.NativeDfsNetwork.Directory.File.Named
#print axioms Paper7.NativeDfsNetwork.Directory.File.Named.ordinary
