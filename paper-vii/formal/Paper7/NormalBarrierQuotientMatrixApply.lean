import Paper7.NormalBarrierQuotientGaussianInsert

/-! A polynomial-time ordinary fold evaluates the entire matrix given
by the binary pivot file at an arbitrary input vector. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.MatrixApply
open QuadraticVerifier BinaryBasis RankReduction.Tape PivotRows
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Task where
  k : ℕ
  as : List (Item k)
  v : X k
def vec (p : Task) := ShiftVector.bytes p.v
def dots (p : Task) (j : ℕ) := (p.as.take j).map (fun a=>bit (form a.2 p.v))
def accum (p : Task) (j : ℕ) := Files.pair (vec p) (dots p j)
def atoms (p : Task) := p.as.map item
def tag_ (p : Task) := Files.pair (listing p.as) (vec p)
def result_ (p : Task) := ShiftVector.bytes (matrix p.as p.v)

theorem done_ (p : Task) : dots p p.as.length=result_ p := by
  rw [dots,List.take_length,result_,ShiftVector.bytes];apply List.ext_getElem
  · simp
  · intro j _ _;simp only [List.getElem_map,List.getElem_ofFn];rfl

theorem step : Computes (FoldFiles.ask atoms accum) (FoldFiles.got atoms accum) := by
  let job:=FoldFiles.Live atoms
  let src:=FoldFiles.ask atoms accum
  let a:=fun x : job=>x.1.as[x.2.val]'(by simpa [atoms] using x.2.isLt)
  let vs:=fun x : job=>vec x.1
  let bits:=fun x : job=>dots x.1 x.2.val
  let atom:=fun x : job=>(atoms x.1)[x.2.val]
  let data:=fun x : job=>accum x.1 x.2.val
  let row_:=fun x : job=>row (a x).2
  let ids:=fun x : job=>ShiftVector.bytes (unit (a x).1)
  have h : Prints src (fun x=>item (a x)) := (fst_ atom data).congr (by intro x;simp [atom,atoms,a])
  have values : Prints src vs := (snd_ atom data).then_ (fst_ vs bits)
  have prior : Prints src bits := (snd_ atom data).then_ (snd_ vs bits)
  have single : Prints src (fun x=>[bit (form (a x).2 x.1.v)]) := PhysicalDot.file (h.then_ (snd_ ids row_)) values
  apply (values.both (prior.append single)).computes.congr
  intro x;change Files.pair _ _=Files.pair _ (dots x.1 (x.2.val+1))
  apply congrArg (Files.pair (vec x.1))
  simp only [dots,List.take_succ_eq_append_getElem (show x.2.val<x.1.as.length by simpa [atoms] using x.2.isLt),
    List.map_append,List.map_cons,List.map_nil,bits,a]

set_option maxHeartbeats 700000 in
theorem file : Computes tag_ result_ := by
  let base:=FoldFiles.base atoms accum
  let L:=fun p : Task=>listing p.as
  have left : Prints tag_ L := fst_ L vec
  have v : Prints tag_ vec := snd_ L vec
  have init : Computes tag_ base := (left.both (v.both (constant tag_ []))).computes.congr (by
    intro p;simp [base,FoldFiles.base,atoms,GaussianInsert.packed_list,accum,dots,L])
  have folded := FoldFiles.polynomial atoms accum step 4 1 (by
    intro p j _
    have num := FoldFiles.length_ (atoms p)
    change (atoms p).length≤(FoldFiles.frames (atoms p)).length at num
    have nsz : p.as.length=(atoms p).length := by simp [atoms]
    have cut : (dots p j).length≤p.as.length := by simp [dots]
    change (Files.pair (vec p) (dots p j)).length ≤ 4*((Files.pair (FoldFiles.frames (atoms p)) (Files.pair (vec p) (dots p 0))).length+1)^1
    simp only [NativeDfsLeaf.Product.pair_size,pow_one];omega)
  have closed : Computes tag_ (fun p=>Files.pair (vec p) (result_ p)) :=
    (init.then_ folded).congr (by intro p;simp [atoms,accum,done_])
  exact closed.second

end Paper7.NormalBarrier.QuotientRecovery.MatrixApply
#print axioms Paper7.NormalBarrier.QuotientRecovery.MatrixApply.file

