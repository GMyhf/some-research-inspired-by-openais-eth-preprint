import Paper7.CreationOrderFibers
import Paper7.NativeDfsFileCallSpace

/-! A conditional paid observation can be witnessed by an actual ordinary
machine delivering a framed label plus the selected data. Subsequent dispatch
retains both the producer's time and the size of the delivered file. -/

namespace Paper7.CreationOrder

open FinitePrecision PromisePrecision NativeDfsControl ReductionLanguages

variable {S Γ:Type*}

structure Delivery (S Γ:Type*) where
  reader : Decider
  port : Fin reader.k
  input : S→Input
  file : S→Input
  label : S→Γ
  payload : S→Input
  decode : Input→Option (Γ×Input)
  decodes : ∀s,decode (file s)=some (label s,payload s)
  time : S→ℕ
  space : S→ℕ
  produced : ∀s,FileCall.Returns reader port (input s) (file s) (time s) (space s)

def dispatch {R:Type*} (d:Delivery S Γ) (costed:Γ→Input→R×ℕ) (s:S) : Option (R×ℕ) :=
  (d.decode (d.file s)).map fun data=>
    let output:=costed data.1 data.2
    (output.1,d.time s+(d.file s).1+output.2)

theorem charged {R:Type*} (d:Delivery S Γ) (costed:Γ→Input→R×ℕ) (s:S) :
    FileCall.Returns d.reader d.port (d.input s) (d.file s) (d.time s) (d.space s) ∧
    dispatch d costed s=some ((costed (d.label s) (d.payload s)).1,
      d.time s+(d.file s).1+(costed (d.label s) (d.payload s)).2) :=
  ⟨d.produced s,by simp [dispatch,d.decodes]⟩

theorem paid_fibers {I:Type*} (d:Delivery S Γ) (r:I→S→ℤ) (L:List ℕ)
    (plans:∀y,List (Layer (Fiber (tag d.label) y))) (w:ℕ) (f:S→Word w) :
    (∀s,FileCall.Returns d.reader d.port (d.input s) (d.file s) (d.time s) (d.space s)) ∧
    (Selected (Program r L) (tag d.label) plans w f ↔
      ∀y,Represents (order ((scheduleOrder r L).map (restrictMap (tag d.label) y)) (plans y)) w (fun s=>f s.val)) :=
  ⟨d.produced,actual_fibers ..⟩

#print axioms charged
#print axioms paid_fibers

end Paper7.CreationOrder
