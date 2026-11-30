import Paper7.NativeDfsFileAlgebra
import Paper7.NativeGraphRawFrame

/-! Assemble a bare parameter/payload file from ordinary programs
that print the measured unary fields and payload on the same caller
word. All occurrences of every field and payload bit are written. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open NativeDfsControl.Parts NativeDfsNetwork.Directory.Creation.Assemble
open NativePhysicalSlots.Stream NativeBinary NativeGraphFrame WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

theorem Prints.congr {α:Type u} {a b c:α→Word} (p:Prints a b) (same:∀i,b i=c i):Prints a c:=by
  obtain ⟨D,o,F,A,e,clk,printed⟩:=p;exact ⟨D,o,F,A,e,clk,fun i=>(printed i).trans (congrArg Fields.word (same i))⟩

theorem copy {α:Type u} (a:α→Word):Prints a a:=by
  apply primitive _ _ source.copy_;intro i;let n:=(a i).length
  exact ((original _).raise (Nat.le_succ _)).copied (n+1) (Nat.le_succ _)

theorem constant {α:Type u} (a:α→Word) (b:Word):Prints a (fun _=>b):=by
  apply primitive _ _ (literal b);intro i;exact literal_ .. 

theorem substitute {α:Type u} (a:α→Word) (b:Bool→Word):Prints a (fun i=>(a i).flatMap b):=by
  apply primitive _ _ (expand b source.copy_);intro i
  let n:=(a i).length;change text_ (n+1) (memory (a i)) (n+1) (expand b source.copy_) (fun _:Fin 1=>n)=_;rw [expanded]
  exact congrArg (List.flatMap b) (((original _).raise (Nat.le_succ _)).copied (n+1) (Nat.le_succ _))

def tally (n:ℕ):Word:=List.replicate n true

theorem Prints.length_ {α:Type u} {a b:α→Word} (p:Prints a b):Prints a (fun i=>tally (b i).length):=
  (p.then_ (substitute b (fun _=>[true]))).congr (fun i=>by rw [←List.map_eq_flatMap,List.map_const'];rfl)

theorem emits_field {α:Type u} {a:α→Word} (hk:k≤252) (f:Fin k) {n:α→ℕ} (p:Prints a (fun i=>tally (n i))):
    Prints a (fun i=>(List.replicate (n i) (.parameter f:RawFamily.Token k)).flatMap (bytes hk)):=by
  let fill:=fun _:Bool=>bytes hk (.parameter f)
  apply (p.then_ (substitute _ fill)).congr
  intro i;induction n i with
  | zero=>rfl
  | succ j ih=>change (List.replicate (j+1) true).flatMap fill=_;rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,List.flatMap_cons];change fill true ++ List.flatMap fill (tally j)=_;rw [ih]

theorem emits_header {α:Type u} (a:α→Word) (hk:k≤252) (ns:α→Fin k→ℕ)
    (fields:∀j,Prints a (fun i=>tally (ns i j))) (n:ℕ) (h:n≤k):
    Prints a (fun i=>(RawFamily.header (ns i) n h).flatMap (bytes hk)):=by
  induction n with
  | zero=>exact constant a []
  | succ n ih=>
    let j:Fin k:=⟨n,h⟩
    have pre:=ih (Nat.le_of_lt h)
    have last_:=emits_field hk j (fields j)
    apply (pre.append last_).congr;intro i;rw [RawFamily.header,List.flatMap_append]

theorem frame {α:Type u} (a:α→Word) (hk:k≤252) (ns:α→Fin k→ℕ) (x:α→Word)
    (fields:∀j,Prints a (fun i=>tally (ns i j))) (payload:Prints a x):
    Prints a (fun i=>Fields.bits (RawFamily.binarySource hk (ns i) (x i))):=by
  have h:=emits_header a hk ns fields k le_rfl
  have b:=payload.then_ (substitute x (fun b=>bytes hk (.payload b)))
  have t:=constant a (bytes hk .end_)
  apply (h.append (b.append t)).congr;intro i
  simp only [RawFamily.binarySource,exact_bytes,RawFamily.file,List.flatMap_append,List.flatMap_map,List.flatMap_singleton,List.append_assoc]

theorem Prints.raw {α:Type u} {a:α→Word} {q:α→Input} {b:α→Word} (source:Prints a (fun i=>Fields.bits (q i)))
    {D:Decider} {o:Fin D.k} {F:Input→Input} {A e:ℕ} (clock:PrintsWithin D o F (fun n=>A*(n+1)^e))
    (output:∀i,Fields.bits (F (q i))=b i):Prints a b:=by
  apply source.then_;refine ⟨D,o,F,A,e,clock,?_⟩;intro i;rw [Fields.word_bits]
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (output i))

end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.frame
