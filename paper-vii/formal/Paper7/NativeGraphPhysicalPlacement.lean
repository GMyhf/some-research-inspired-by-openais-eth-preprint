import Paper7.NativeGraphLayoutFile
import Paper7.NativeGraphRealEnvelope

/-! Bare incidence gives the original active algorithm's complete
compact physical packet forest, with charged labels, slot assignment,
both literal bits, all padding words and actual machine termination. -/
namespace Paper7.NativeGraphWriter
open NativeGraphTable NativeGraphLabels NativeGraphProgram NativeGraphMeasure NativeGraphTrial NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem ordinary_layout:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^b) ∧
    ∀E V B s δ h (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool),0<δ→6≤(s/δ).log2→NativePrinted.leafThreshold s (s/δ).log2<E→
    (∀j,Fintype.card {i:Fin E//x i=j}≤NativePhysicalSlots.Packing.degree s δ)→
    (∀j,Fintype.card {i:Fin E//y i=j}≤NativePhysicalSlots.Packing.degree s δ)→
    let a:=NativePrinted.exponent (s/δ).log2 h;let tag:=graphTag x y a
    f (RawFamily.binarySource (by decide:4≤252) (values E V B a) (rawEdges x y Y X))=layout x y a Y X ∧
    Function.Injective (placement tag) ∧ packets tag*2^a≤3*E ∧
    (∀d g,8*(Fintype.card (lane tag false d g)+Fintype.card (lane tag true d g))<E) ∧
    (∀i d,NativePhysicalSlots.rowTag (NativePhysicalSlots.symbols (labels tag) d) d.val (placement tag i).1 (placement tag i).2=finalWord x y (.inl (x i)) d ∧
     NativePhysicalSlots.colTag (NativePhysicalSlots.symbols (labels tag) d) d.val (placement tag i).1 (placement tag i).2=finalWord x y (.inr (y i)) d):=by
  obtain ⟨D,o,f,A,b,first_,prep⟩:=NativeGraphMeasure.output
  obtain ⟨M,m,g,C,d,final_,emits⟩:=physical (by decide:7≤252) whole bindLayout u end_
  obtain ⟨Z,z,cost⟩:=composed first_ final_
  refine ⟨call D o M,Preparation.slot o m,g∘f,Z,z,cost,?_⟩
  intro E V B s δ h x y Y X δpos large_ active dl dr
  let a:=NativePrinted.exponent (s/δ).log2 h;let tag:=graphTag x y a
  obtain ⟨unique_,size,_,child,labels_⟩:=packed x y s δ h δpos large_ active dl dr
  have side:packets tag≤3*E:=(Nat.le_mul_of_pos_right (packets tag) (Nat.two_pow_pos a)).trans size
  have gr:=active_grid s δ h E (by omega) active
  have word_:W a≤E+1:=by
    have here:W a≤64^(2*a):=Nat.pow_le_pow_right (by decide:0<64) (by omega)
    exact (here.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)).trans gr.2.1)).trans (Nat.le_succ E)
  have pos:0<u.eval (widths E V B a):=by rw [show u.eval (widths E V B a)=sum_ E V B a from budget_ ..];unfold sum_;omega
  simp only [Function.comp_apply];rw [prep E V B a x y Y X word_]
  refine ⟨?_,unique_,size,child,labels_⟩
  have out:Fields.bits (g (RawFamily.binarySource (by decide:7≤252) (widths E V B a) (rawEdges x y Y X)))=Fields.bits (layout x y a Y X):=
    (emits _ _ pos).trans (layout_bytes x y Y X word_ side)
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word out).trans (Fields.word_bits _))

theorem layout_length (x:Fin E→Fin V) (y:Fin E→Fin B) (a:ℕ) (Y X:Fin E→Bool):
    let tag:=graphTag x y a;let P:=packets tag
    (layout x y a Y X).1=8*(E+a+P+(E*(P.size+a+2)+12*a*P)+1):=by
  let tag:=graphTag x y a;let P:=packets tag
  change (RawFamily.file (![E,a,P]:Fin 3→ℕ) (geometry (placement tag) Y X++NativePhysicalSlots.File.words (labels tag))).length*8=_
  simp only [RawFamily.file,RawFamily.header,List.length_append,List.length_replicate,List.length_map,List.length_nil,List.length_singleton,
    Nat.zero_add,graph_length,words_length]
  change (E+a+P+(E*edgeWidth a P+P*(2*a)*6)+1)*8=_
  unfold edgeWidth;ring
end Paper7.NativeGraphWriter
#print axioms Paper7.NativeGraphWriter.ordinary_layout
