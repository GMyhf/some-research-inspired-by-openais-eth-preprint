import Paper7.NormalBarrierQuotientTriangular
import Paper7.NormalBarrierQuotientReverseFrames
import Paper7.NormalBarrierQuotientTranslatedTest

/-! Reverse the actual pivot rows and target bits, then carry out back
substitution on their physical files. The returned k-bit word solves the
original matrix equation by one polynomial-time ordinary evaluation. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.Triangular
open QuadraticVerifier BinaryBasis RankReduction.Tape PivotRows
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Case where
  k : ℕ
  ls : List (Item k×Bool)
def atoms (p : Case) := p.ls.map fun a=>item a.1
def bits (p : Case) := p.ls.map Prod.snd
def x_ (p : Case) (j : ℕ) := (p.ls.take j).foldl (fun x a=>adjust a.1 a.2 x) 0
def buf (p : Case) (j : ℕ) := Files.pair ((bits p).drop j) (ShiftVector.bytes (x_ p j))
def src (p : Case) := Files.pair (tally p.k) (Files.pair (FoldFiles.frames (atoms p)) (bits p))

theorem step : Computes (FoldFiles.ask atoms buf) (FoldFiles.got atoms buf) := by
  let job:=FoldFiles.Live atoms
  let s:=FoldFiles.ask atoms buf
  let here:=fun p : job=>p.1.ls[p.2.val]'(by simpa [atoms] using p.2.isLt)
  let hdr:=fun p : job=>(atoms p.1)[p.2.val]
  let context:=fun p : job=>buf p.1 p.2.val
  let piv:=fun p : job=>ShiftVector.bytes (unit (here p).1.1)
  let row_:=fun p : job=>row (here p).1.2
  let v:=fun p : job=>ShiftVector.bytes (x_ p.1 p.2.val)
  let remain:=fun p : job=>(bits p.1).drop p.2.val
  let rest:=fun p : job=>(bits p.1).drop (p.2.val+1)
  let target:=fun p : job=>(here p).2
  have record_ : Prints s (fun p=>Files.pair (piv p) (row_ p)) := (fst_ hdr context).congr (by
    intro p;simp only [hdr,atoms,List.getElem_map,here,piv,row_,item])
  have xfile : Prints s v := (snd_ hdr context).then_ (snd_ remain v)
  have yfile : Prints s (fun p=>target p::rest p) := ((snd_ hdr context).then_ (fst_ remain v)).congr (by
    intro p;have len : p.2.val<(bits p.1).length := by simpa [bits,atoms] using p.2.isLt
    change (bits p.1).drop p.2.val=_
    rw [←List.getElem_cons_drop len];simp only [bits,List.getElem_map,target,here,rest])
  have dotfile : Prints s (fun p=>[bit (form (here p).1.2 (x_ p.1 p.2.val))]) := PhysicalDot.file record_.second xfile
  have test:=TranslatedTest.equal_ dotfile (yfile.then_ (NativeDfsLeaf.MaskFile.takeBit target rest))
  have change_:=ShiftVector.add xfile record_.first
  have ready:=NativeDfsLeaf.MaskFile.choose test xfile change_
  apply ((yfile.then_ (dropOne target rest)).both ready).computes.congr;intro p
  change Files.pair (rest p) _=Files.pair (rest p) (ShiftVector.bytes (x_ p.1 (p.2.val+1)))
  apply congrArg (Files.pair (rest p))
  have bound : p.2.val<p.1.ls.length := by simpa [atoms] using p.2.isLt
  have sigma : x_ p.1 (p.2.val+1)=adjust (here p).1 (here p).2 (x_ p.1 p.2.val) := by
    simp only [x_,List.take_succ_eq_append_getElem bound,List.foldl_append,List.foldl_cons,List.foldl_nil,here]
  rw [sigma,adjust];by_cases z:bit (form (here p).1.2 (x_ p.1 p.2.val))=(here p).2 <;>simp [target,v,z]

set_option maxHeartbeats 650000 in
theorem folded : Computes src (fun p=>ShiftVector.bytes (x_ p p.ls.length)) := by
  let w:=fun p : Case=>tally p.k
  let l:=fun p : Case=>FoldFiles.frames (atoms p)
  let args:=fun p=>Files.pair (l p) (bits p)
  have dim : Prints src w := fst_ w args
  have data := snd_ w args
  have zero : Prints src (fun p=>ShiftVector.bytes (0:X p.k)) := (BinaryModulus.Physical.Slice.zeros dim).congr (by
    intro p;rw [←ShiftVector.digits];apply congrArg ShiftVector.bytes;funext i;simp [RankReduction.Physical.Walsh.character])
  have begin : Computes src (FoldFiles.base atoms buf) := ((data.then_ (fst_ l bits)).both ((data.then_ (snd_ l bits)).both zero)).computes.congr
    (by intro p;simp [FoldFiles.base,buf,x_,l])
  have main:=FoldFiles.polynomial atoms buf step 2 1 (by
    intro p j _
    have droplen:((bits p).drop j).length≤(bits p).length := by simp
    change (Files.pair _ (ShiftVector.bytes (x_ p j))).length≤2*((Files.pair _ (Files.pair ((bits p).drop 0) (ShiftVector.bytes (x_ p 0)))).length+1)^1
    simp only [NativeDfsLeaf.Product.pair_size,ShiftVector.size,pow_one,List.drop_zero];omega)
  have done_ : Computes src (fun p=>Files.pair [] (ShiftVector.bytes (x_ p p.ls.length))) :=
    (begin.then_ main).congr (by intro p;simp only [atoms,List.length_map,buf,bits,List.drop_eq_nil_iff.mpr (show (p.ls.map Prod.snd).length≤p.ls.length by simp)])
  exact done_.second

structure Input where
  k : ℕ
  as : List (Item k)
  y : X as.length
def input (p : Input) := Files.pair (tally p.k) (Files.pair (listing p.as) (ShiftVector.bytes p.y))
def task (p : Input) : Case := ⟨p.k,(tags p.as p.y).reverse⟩

theorem file : Computes input (fun p=>ShiftVector.bytes (inverse p.as p.y)) := by
  let w:=fun p : Input=>tally p.k
  let a:=fun p : Input=>listing p.as
  let y:=fun p : Input=>ShiftVector.bytes p.y
  let rest:=fun p=>Files.pair (a p) (y p)
  have sub:=snd_ w rest
  have rows_ := sub.then_ (fst_ a y)
  have rhs := sub.then_ (snd_ a y)
  have rev := FoldFiles.reverse_file.reindex (fun p : Input=>p.as.map item)
  have flipped : Computes input (fun p=>FoldFiles.frames (atoms (task p))) := (rows_.computes.then_ (rev.source_congr
    (fun p=>GaussianInsert.packed_list p.as))).congr (by
      intro p;unfold atoms task;simp only [List.map_reverse];apply congrArg FoldFiles.frames;apply congrArg List.reverse
      simpa only [List.map_map,Function.comp_def] using (congrArg (List.map item) (records p.as p.y)).symm)
  have last_ : Prints input (fun p=>bits (task p)) := (rhs.then_ (WordRows.reverse_file y)).congr (by
    intro p;unfold bits task;rw [List.map_reverse,targets])
  have prepared : Computes input (src∘task) := (fst_ w rest).computes.both (flipped.both last_.computes)
  apply (prepared.then_ (folded.reindex task)).congr
  intro p;apply congrArg ShiftVector.bytes
  change ((tags p.as p.y).reverse.take (tags p.as p.y).reverse.length).foldl _ _= _
  rw [List.take_length,List.foldl_reverse];rfl

end Paper7.NormalBarrier.QuotientRecovery.Triangular
#print axioms Paper7.NormalBarrier.QuotientRecovery.Triangular.file

