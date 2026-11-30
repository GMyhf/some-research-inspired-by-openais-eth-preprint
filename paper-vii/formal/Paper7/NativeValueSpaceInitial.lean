import Paper7.NativeValueSpaceWindowLaw

/-! The starting finite window is printed from the original binary
input alone. The zero/one presence track distinguishes trailing zero
symbols. Window size is linear in the clock and input length for each
fixed transition table. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceWindow
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation
  Relativized ReductionLanguages MainUniform Numbers
set_option maxHeartbeats 1100000
attribute [local irreducible] Prints Computes
def seedData (x:Files.Word) (b:Fin 2):Files.Word:=if b=0 then x else List.replicate x.length true
theorem data_size (x:Files.Word) (b:Fin 2):(seedData x b).length=x.length:=by simp [seedData];split <;>simp

theorem initial_bits (x:Files.Word) (b:Fin 2) (R:ℕ) (fit:x.length≤R):
    List.ofFn (fun j:BoundedSpace.Pos R=>RawWriter.sourceCell (Fields.word x) (BoundedSpace.place R j) b)=
      List.replicate R false++(seedData x b++List.replicate (R+1-x.length) false):=by
  let n:=x.length;let m:=seedData x b;have mlen:m.length=n:=data_size ..;have le:n≤R:=fit
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate,data_size];omega
  intro j left right
  rw [List.getElem_ofFn]
  change RawWriter.sourceCell (Fields.word x) ((j:ℤ)-(R:ℤ)) b=_
  by_cases lo:j<R
  · have below:(j:ℤ)-R<0:=by omega
    rw [List.getElem_append_left (by simpa using lo),List.getElem_replicate]
    simp only [RawWriter.sourceCell,below,if_true]
  have cap:¬(j:ℤ)-R<0:=by omega
  have pos:((j:ℤ)-(R:ℤ)).toNat=j-R:=by omega
  rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt lo)]
  simp only [List.length_replicate]
  by_cases inside:j-R<n
  · rw [List.getElem_append_left (by simpa [data_size] using inside)]
    have size:(Fields.word x).1=n:=rfl
    simp only [RawWriter.sourceCell,cap,if_false,pos,size,inside,dif_pos]
    fin_cases b <;>simp [seedData,Fields.word]
  · rw [List.getElem_append_right (by simpa [data_size] using Nat.le_of_not_gt inside),List.getElem_replicate]
    simp [RawWriter.sourceCell,cap,pos,show ¬j-R<(Fields.word x).1 from inside]

theorem words_bound (n B:ℕ) (f:Fin n→Files.Word) (h:∀i,(f i).length≤B):
    (CircuitRace.words f).length≤n*(2*B+1):=by
  induction n with
  | zero=>simp [CircuitRace.words]
  | succ n ih=>
    rw [CircuitRace.words,Product.pair_size,Nat.succ_mul n (2*B+1)]
    have rest:=ih (fun i=>f i.succ) (fun i=>h i.succ);have first:=h 0;omega
theorem file_bound (w:Window q k):w.file.length≤2*w.radius+2*q+k*(2*(10*w.radius+5)+1)+2:=by
  have bound(i:Fin k):(w.bank i).length≤10*w.radius+5:=by
    simp only [Window.bank,Product.pair_size,tally,List.length_replicate,List.length_ofFn]
    have h:=(w.heads i).isLt;change _<2*w.radius+1 at h;omega
  have bs:=words_bound k _ w.bank bound
  simp only [Window.file,Product.pair_size,tally,List.length_replicate,List.length_ofFn];omega

def nominal (M:Relativized.Machine q k):Decider:=⟨q,k,⟨Vector.replicate _ none⟩,M.control,M.accept⟩
theorem init_tape (M:Relativized.Machine q k) (x:Files.Word) (i:Fin k) (z:ℤ) (b:Fin 2):
    (M.initial (Fields.word x)).tape i z b=if i.val=0 then RawWriter.sourceCell (Fields.word x) z b else false:=
  CircuitRace.ordinary_initial_tape (nominal M) x i z b

theorem zero_pos (R:ℕ):(BoundedSpace.index_ R 0).val=R:=by have h:=location (z:=0) (R:=R) (by omega);omega

theorem initial_file {α:Type} (M:Relativized.Machine q k) (s:α→Files.Word) (R:α→ℕ)
    (rad:Prints s (fun a=>tally (R a))) (fit:∀a,(s a).length≤R a):
    Prints s (fun a=>(pack (R a) (M.initial (Fields.word (s a)))).file):=by
  let W:=fun a=>pack (R a) (M.initial (Fields.word (s a)))
  have blank {m:α→ℕ} (extent:Numbers.N s m):Prints s (fun a=>List.replicate (m a) false):=by
    apply ((Capped.totalize extent).then_ (substitute _ (fun _=>[false]))).congr
    intro a;rw [←List.map_eq_flatMap];simp [tally]
  have data_ (b:Fin 2):Prints s (fun a=>seedData (s a) b):=by
    by_cases eq:b=0
    · simpa only [seedData,eq,if_true] using copy s
    · simpa only [seedData,eq,if_false,tally] using (copy s).length_
  have tot:=plus (mul (const s 2) rad.computes) (const s 1)
  have tail_:=minus (plus rad.computes (const s 1)) (copy s).length_.computes
  have row (i:Fin k) (b:Fin 2):Prints s (fun a=>List.ofFn ((W a).tracks i b)):=by
    by_cases port:i.val=0
    · apply ((blank rad.computes).append ((data_ b).append (blank tail_))).congr;intro a
      simpa only [W,pack,init_tape,port,if_true] using (initial_bits (s a) b (R a) (fit a)).symm
    · apply (blank tot).congr;intro a
      simp only [W,pack,init_tape,port,if_false,List.ofFn_const]
  have head (i:Fin k):Prints s (fun a=>tally ((W a).heads i).val):=by
    apply rad.congr;intro a;change tally (R a)=tally (BoundedSpace.index_ (R a) 0).val;rw [zero_pos]
  have bank_ (i:Fin k):Prints s (fun a=>(W a).bank i):=(head i).both ((row i 0).both (row i 1))
  exact rad.both ((constant s (List.ofFn M.control)).both (CircuitRace.words_write s (fun a=>(W a).bank) bank_))
end Paper7.NativeValueOracle.SpaceWindow
#print axioms Paper7.NativeValueOracle.SpaceWindow.file_bound
#print axioms Paper7.NativeValueOracle.SpaceWindow.initial_file
