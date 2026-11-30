import Paper7.NormalBarrierQuotientFoldFiles

/-! The Gaussian residual is obtained by folding over actual physical
pivot records. The resulting machine appends exactly the row and first
nonzero pivot prescribed by the verified binary elimination routine. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.GaussianInsert
open QuadraticVerifier BinaryBasis RankReduction.Tape PivotRows
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def reduce (as : List (Item k)) (q : Row k) := as.foldl (fun q a=>clear a q) q
theorem inserted (q : Row k) (as : List (Item k)) : insertRow q as=as++fresh (reduce as q) := by
  induction as generalizing q with
  | nil=>rfl
  | cons a as ih=>simp only [insertRow,List.cons_append];rw [ih];rfl

theorem packed_list (as : List (Item k)) : FoldFiles.frames (as.map item)=listing as := by
  induction as with
  | nil=>rfl
  | cons a as ih=>simp only [List.map_cons,FoldFiles.frames,listing,ih]

theorem clear_file {α : Type} {s : α→Word} {k : α→ℕ} (a : (x:α)→Item (k x)) (q : (x:α)→Row (k x))
    (actual : Prints s (fun x=>item (a x))) (arg : Prints s (fun x=>row (q x))) :
    Prints s (fun x=>row (clear (a x) (q x))) := by
  let p := fun x=>ShiftVector.bytes (unit (a x).1)
  let r := fun x=>row (a x).2
  have pivot : Prints s p := actual.then_ (fst_ p r)
  have prior : Prints s r := actual.then_ (snd_ p r)
  let on := fun x=>bit (entry (q x) (a x).1)
  have test : Prints s (fun x=>[on x]) := (PhysicalDot.file arg pivot).congr (by
    intro x;change [bit (dot (entry (q x)) (unit (a x).1))]=_
    rw [unit_eq];exact congrArg (fun z=>[bit z]) (unit_value (q x) (a x).1))
  have plus : Prints s (fun x=>row (addRow (q x) (a x).2)) := (ShiftVector.add arg prior).congr (by
    intro x;apply congrArg ShiftVector.bytes;exact (funext (entry_add (q x) (a x).2)).symm)
  apply (NativeDfsLeaf.MaskFile.choose test plus arg).congr;intro x
  rcases field_zero_or_one (entry (q x) (a x).1) with no|yes
  · simp [clear,on,bit,no]
  · simp [clear,on,bit,yes]

structure Task where
  k : ℕ
  as : List (Item k)
  q : Row k
def atoms (p : Task) := p.as.map item
def mid (p : Task) (j : ℕ) := reduce (p.as.take j) p.q
def buf (p : Task) (j : ℕ) := row (mid p j)
def tag_ (p : Task) := Files.pair (listing p.as) (row p.q)

theorem progressed (p : Task) (j : ℕ) (lt_ : j<p.as.length) :
    mid p (j+1)=clear p.as[j] (mid p j) := by
  simp only [mid,reduce,List.take_succ_eq_append_getElem lt_,List.foldl_append,List.foldl_cons,List.foldl_nil]

set_option maxHeartbeats 1400000 in
theorem file : Computes tag_ (fun p=>listing (insertRow p.q p.as)) := by
  let job := FoldFiles.Live atoms
  let addr := FoldFiles.ask atoms buf
  let head := fun x : job=>x.1.as[x.2.val]'(by simpa [atoms] using x.2.isLt)
  let q := fun x : job=>mid x.1 x.2.val
  have atom : Prints addr (fun x=>item (head x)) :=
    (fst_ (fun x : job=>(atoms x.1)[x.2.val]) (fun x=>buf x.1 x.2.val)).congr (by intro x;simp [atoms,head])
  have arg : Prints addr (fun x=>row (q x)) := snd_ (fun x : job=>(atoms x.1)[x.2.val]) (fun x=>buf x.1 x.2.val)
  have work : Computes addr (FoldFiles.got atoms buf) := (clear_file head q atom arg).computes.congr (by
    intro x;apply congrArg row
    exact (progressed x.1 x.2.val (by simpa [atoms] using x.2.isLt)).symm)
  have repr (x : Task) : FoldFiles.base atoms buf x=tag_ x := by simp [FoldFiles.base,atoms,packed_list,buf,mid,reduce,tag_]
  have local_ := FoldFiles.polynomial atoms buf work 1 1 (by
    intro p j _
    calc (buf p j).length=p.k := ShiftVector.size _
         _ ≤ 1*((FoldFiles.base atoms buf p).length+1)^1 := by
           rw [repr];simp only [tag_,NativeDfsLeaf.Product.pair_size,row,ShiftVector.size,pow_one,one_mul];omega)
  have res_ : Computes tag_ (fun p=>row (reduce p.as p.q)) :=
    (local_.source_congr repr).congr (by intro p;simp [atoms,buf,mid])
  have extra : Computes tag_ (fun p=>listing (fresh (reduce p.as p.q))) :=
    res_.then_ (new_file.reindex (fun p : Task=>(⟨p.k,reduce p.as p.q⟩:PivotRows.Task))).computes
  have original : Prints tag_ (fun p=>listing p.as) := fst_ (fun p : Task=>listing p.as) (fun p=>row p.q)
  apply (original.computes.append extra).congr;intro p;rw [inserted,list_append]

end Paper7.NormalBarrier.QuotientRecovery.GaussianInsert
#print axioms Paper7.NormalBarrier.QuotientRecovery.GaussianInsert.file

