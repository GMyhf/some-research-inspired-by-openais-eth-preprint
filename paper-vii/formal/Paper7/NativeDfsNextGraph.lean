import Paper7.NativeDfsChildPhysical
import Paper7.NativeDfsChildEnvelope

noncomputable section
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeBinary NativeGraphQuery
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem ordinary_child:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^b) ∧
    ∀E V B a (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool) (d:Fin a) (g:Fin 64) (next:ℕ),
    W a≤E+1→packets (graphTag x y a)≤3*E→next≤E→
    let r:=rowGroup x y d;let c:=colGroup x y d;let e:=childE x y r c g;let n:=childV r c g;let pk:=packets (graphTag x y a)
    f (RawFamily.binarySource (by decide:14≤252) (parentDims E V B a d.val g.val next) (rawEdges x y Y X))=
      RawFamily.binarySource (by decide:4≤252) (values e n pk next) (childBytes x y d g):=by
  obtain ⟨D,o,f,A,b,survey,done_⟩:=measure_file
  obtain ⟨M,m,q,C,t,writer,writes⟩:=physical (by decide:19≤252) build emitSource smallLimit finish
  obtain ⟨K,c,clock⟩:=NativeGraphProgram.composed survey writer
  refine ⟨call D o M,Preparation.slot o m,q∘f,K,c,clock,?_⟩
  intro E V B a x y Y X d g next we density bounded
  let src:=parentDims E V B a d.val g.val next
  let xs:=rawEdges x y Y X;let v:=observed src;let t:=coord E V B a d.val g.val next
  have keys:Family.Window.args args10 v=t:=arg_values src
  have UV:limit.eval t=sum_ E V B a:=by simp only [limit,t,coord,Term.lifted];exact budget_ .. 
  have sz:smallLimit.eval v=limit.eval t:=(Family.Window.term_value ..).trans (congrArg (limit.eval ·) keys)
  have pos:0<smallLimit.eval v:=by rw [sz,UV];unfold sum_;omega
  have first_:f (RawFamily.binarySource (by decide) src xs)=measured src xs:=
    done_ src xs we d.isLt.le
  have printed:=writes v (pre src xs) pos
  have mid:=intermediate src x y Y X
  have result:=kernel_writes x y Y X d g next we density bounded
  have same:=printed.trans (mid.trans result)
  change q (f (RawFamily.binarySource _ src xs))=_
  rw [first_]
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word same).trans (Fields.word_bits _))

theorem next_original:∃Z:Decider,∃o:Fin Z.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin Z o f (fun n=>A*(n+1)^b) ∧
    ∀E V B s δ j (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool)
    (d:Fin (NativePrinted.exponent (s/δ).log2 j)) (g:Fin 64),0<δ→6≤(s/δ).log2→NativePrinted.leafThreshold s (s/δ).log2<E→
    (∀v,Fintype.card {i:Fin E//x i=v}≤degree s δ)→(∀v,Fintype.card {i:Fin E//y i=v}≤degree s δ)→
    let a:=NativePrinted.exponent (s/δ).log2 j;let next:=NativePrinted.exponent (s/δ).log2 (j+1)
    let r:=rowGroup x y d;let c:=colGroup x y d;let e:=childE x y r c g;let n:=childV r c g;let pk:=packets (graphTag x y a)
    f (RawFamily.binarySource (by decide:14≤252) (parentDims E V B a d.val g.val next) (rawEdges x y Y X))=
      RawFamily.binarySource (by decide:4≤252) (values e n pk next) (childBytes x y d g) ∧
    8*e<E ∧ (∀v,Fintype.card {i:Fin e//leftID x y r c g i=v}≤degree s δ) ∧
      (∀p,Fintype.card {i:Fin e//rightID x y r c g (placement (graphTag x y a)) i=p}≤degree s δ):=by
  obtain ⟨Z,o,f,A,b,clock,real⟩:=ordinary_child
  refine ⟨Z,o,f,A,b,clock,?_⟩
  intro E V B s δ j x y Y X d g δpos large active dl dr
  let a:=NativePrinted.exponent (s/δ).log2 j;let nx:=NativePrinted.exponent (s/δ).log2 (j+1)
  obtain ⟨_,size,_,_,_⟩:=packed x y s δ j δpos large active dl dr
  have old_:=active_grid s δ j E (by omega) active
  have later:=active_grid s δ (j+1) E (by omega) active
  have more:W a≤E+1:=by
    have h:W a≤64^(2*a):=Nat.pow_le_pow_right (by decide:0<64) (by omega)
    exact (h.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)).trans old_.2.1)).trans (Nat.le_succ E)
  have pfit:packets (graphTag x y a)≤3*E:=(Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans size
  have nfit:nx≤E:=(Nat.lt_two_pow_self (n:=nx)).le.trans later.2.2
  exact ⟨real E V B a x y Y X d g nx more pfit nfit,successor_bounds x y s δ j δpos large active dl dr d g⟩

end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.next_original
