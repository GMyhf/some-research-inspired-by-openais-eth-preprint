import Paper7.NormalBarrierSparseWalshCITapeRadixUnpack

/-! The entire packed stream is decoded in two transitions per symbol.
The theorem includes empty files and zero key widths. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RadixInput
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming
open QuotientRecovery.WalshTape CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open Loader (sourceGlyph digitFile frame appended moreTickets packet begin_ prefix_ prefix_len given)
abbrev Cell_ := Bool×Bool
def packed (xs:List Cell_) :=xs.flatMap fun p=>[p.1,p.2]
def tokens (xs:List Cell_) : List Digit:=xs.map some

theorem item (k:ℕ) (x:List Bool) (i:ℤ) (fs:List Digit) (a b:Bool)
    (live:sourceGlyph x i 1=true) (hi:sourceGlyph x i 0=a) (lo:sourceGlyph x (i+1) 0=b) :
    run machine (frame 2 x i fs fs.length k 0) 2=
      frame 2 x (i+2) (fs++[some (a,b)]) (fs.length+1) k 0 := by
  let ph:Loader.Phase:=if a then 4 else 3
  have first:=motion 2 ph x i fs fs.length k 0 2 1 1 (by
    change (if sourceGlyph x i 1 then _ else _)=_
    rw [live];change some ({phase:=if sourceGlyph x i 0 then 4 else 3,src:=2,bank:=1,count:=1}:Loader.Edit)=_
    rw [hi])
  let e:Loader.Edit:={phase:=2,src:=2,bank:=2,count:=1,digit:=some (a,b)}
  have second:=one ph x (i+1) fs fs.length k 0 e (by cases a <;> simp [route,ph,e,lo]) (fun _=>rfl) (by simp [e])
  change step machine (step machine (frame 2 x i fs fs.length k 0))=_
  rw [first]
  simpa only [e,appended,Option.elim_some,moreTickets,Bool.false_eq_true,if_false,
    show displacement (1:Fin 3)=0 from rfl, show displacement (2:Fin 3)=1 from rfl,
    add_zero,show i+1+1=i+2 by omega] using second

theorem rows (k:ℕ) (pre:List Bool) (xs:List Cell_) (fs:List Digit) :
    let x:=pre++packed xs
    run machine (frame 2 x pre.length fs fs.length k 0) (2*xs.length)=
      frame 2 x x.length (fs++tokens xs) (fs++tokens xs).length k 0 := by
  induction xs generalizing pre fs with
  | nil=>simp [packed,tokens,run]
  | cons a xs ih=>
    let x:=pre++packed (a::xs)
    let pre':=pre++[a.1,a.2]
    let fs':=fs++[some a]
    have eq_:x=pre'++packed xs:=by simp [x,pre',packed,List.append_assoc]
    have val:sourceGlyph x pre.length 0=a.1 ∧ sourceGlyph x pre.length 1=true := by
      exact Scratch.Map.raw_here pre (a.2::packed xs) a.1
    have bit_:sourceGlyph x ((pre.length:ℤ)+1) 0=a.2 := by
      have val_:=Scratch.Map.raw_here (pre++[a.1]) (packed xs) a.2
      have source:(pre++[a.1])++a.2::packed xs=x:=by simp [x,packed,List.append_assoc]
      simpa only [source,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] using val_.1
    have pair_:=item k x pre.length fs a.1 a.2 val.2 val.1 bit_
    have next:=ih pre' fs'
    change run machine (frame 2 x pre.length fs fs.length k 0) (2*(xs.length+1))=_
    rw [show 2*(xs.length+1)=2+2*xs.length by omega,Sequential.run_add,pair_]
    have head_:(pre.length:ℤ)+2=pre'.length:=by simp [pre']
    have out_:(fs.length:ℤ)+1=fs'.length:=by simp [fs']
    have data_:fs++tokens (a::xs)=fs'++tokens xs:=by simp [tokens,fs',List.append_assoc]
    change run machine (frame 2 x ((pre.length:ℤ)+2) fs' ((fs.length:ℤ)+1) k 0) (2*xs.length)=
      frame 2 x x.length (fs++tokens (a::xs)) (fs++tokens (a::xs)).length k 0
    rw [head_,out_,data_,eq_];exact next

def cost (k n:ℕ) :=2*k+2+2*n+(n+2)
theorem loaded (k:ℕ) (xs:List Cell_) :
    let x:=packet k (packed xs)
    let S:=frame 6 x x.length (tokens xs) 0 k 0
    run machine (frame 0 x 0 [] 0 0 0) (cost k xs.length)=S ∧ Repeat.fetch machine S=none := by
  let x:=packet k (packed xs)
  have eq_:x=prefix_ k++packed xs:=given ..
  have main:=rows k (prefix_ k) xs []
  change run machine (frame 2 (prefix_ k++packed xs) _ [] 0 k 0) _=_ at main
  rw [←eq_,prefix_len] at main
  simp only [List.nil_append] at main
  have live:Files.live (tokens xs):=by intro d hd;obtain ⟨v,_,rfl⟩:=List.mem_map.mp hd;rfl
  have back:=rewind k x x.length (tokens xs) live (Relativized.Counter.after_cell (Fields.word x))
  have size:(tokens xs).length=xs.length:=by simp [tokens]
  dsimp only
  refine ⟨?_,?_⟩
  · dsimp only [cost];rw [Sequential.run_add machine _ (2*k+2+2*xs.length) (xs.length+2),
      Sequential.run_add machine _ (2*k+2) (2*xs.length),header]
    change run machine (run machine (frame 2 x (begin_ k) [] 0 k 0) (2*xs.length)) (xs.length+2)=_
    rw [main,←size,back]
  · rw [instruction];rfl

end Paper7.NormalBarrier.SparseWalshCI.RadixInput
#print axioms Paper7.NormalBarrier.SparseWalshCI.RadixInput.loaded

