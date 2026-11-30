import Paper7.DensePacketPrepare

/-! Ordinary production of a complete local request from exact source
marginals and genuine numbered row/column slots. No kernel values,
marginal differences, or prepared operand arrays occur in the input. -/
noncomputable section
namespace Paper7.DenseCreation
open DensePacketRing NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.RingFiles
open MainUniform MainUniform.Numbers MainUniform.SumDispatch FinitePrecision
open NativePackets NativeDfsActive.Probe
attribute [local irreducible] Computes Prints
attribute [local irreducible] SideInput.unary SideInput.archive
set_option maxHeartbeats 350000

structure Endpoint (m a : ℕ) where
  edge : Fin m
  slot : Fin (2^a)
def Endpoint.file {m a} (x : Endpoint m a) := pair (tally x.edge.val) (tally x.slot.val)
structure Geometry (m n a : ℕ) where
  rows : ℕ
  cols : ℕ
  r : Fin rows → Endpoint m a
  c : Fin cols → Endpoint n a
def Geometry.file {m n a} (g : Geometry m n a) := pair (tally g.rows) (pair (tally g.cols)
    (pair (Records.serial (List.ofFn (fun j => (g.r j).file))) (Records.serial (List.ofFn (fun j => (g.c j).file)))))

structure Local where
  l : SideInput
  r : SideInput
  s : ℕ
  w : ℕ
  a : ℕ
  t : FinitePrecision.Word (a+1)
  j : ℕ
  room : j < 2^PermissionModulusSchedule.degree s
  data : Geometry l.m r.m a

namespace Local
def arg (u : Local) : Data := ⟨u.s,u.w,1,u.j,u.room⟩
def par (u : Local) : Fin 2 → ℕ := ![2^u.a,u.t.val]
def file (u : Local) := pair u.arg.source (pair (tuple u.par) (pair u.data.file (pair u.l.archive u.r.archive)))
def kernel (u : Local) (i : Fin u.data.rows) (j : Fin u.data.cols) : Kernel.Job :=
  ⟨u.arg,u.a,u.t,(u.data.r i).slot,(u.data.c j).slot⟩
def contents (u : Local) : Contents u.s u.w 1 := ⟨u.data.rows,u.data.cols,
  fun i b => (u.l.unary (u.data.r i).edge (if b then 1 else 0) : Element u.s u.w 1),
  fun j b => (u.r.unary (u.data.c j).edge (if b then 1 else 0) : Element u.s u.w 1),
  fun i j => (u.kernel i j).power⟩
def packet (u : Local) := u.contents.packet
def rows_ (u : Local) := u.data.rows
def cols_ (u : Local) := u.data.cols
def rd (z : Item rows_) := (z.1.data.r z.2).file
def cd (z : Item cols_) := (z.1.data.c z.2).file

theorem field_ (i : Fin 4) : N file (fun u => u.arg.v i) := (copy file).first.computes.then_ ((fixed i).computes.reindex arg)
theorem fpar (i : Fin 2) : N file (fun u => u.par i) := (copy file).second.first.computes.then_ (tuple_field par i).computes
theorem read_r : Computes (key file (n:=rows_)) rd := by
  have c := (copy (key file (n:=rows_))).computes
  exact ClausePrefix.Raw.getFin (fun z : Item rows_ => fun i => (z.1.data.r i).file) Sigma.snd c.first.second.second.first.second.second.first c.second
theorem read_c : Computes (key file (n:=cols_)) cd := by
  have c := (copy (key file (n:=cols_))).computes
  exact ClausePrefix.Raw.getFin (fun z : Item cols_ => fun i => (z.1.data.c i).file) Sigma.snd c.first.second.second.first.second.second.second c.second

theorem row (b : Bool) : Words.Out (key file (n:=rows_)) (Local.w ∘ Sigma.fst)
    (fun z => z.1.l.unary (z.1.data.r z.2).edge (if b then 1 else 0)) := by
  have c := SumDispatch.source file rows_
  have arc : Computes file (SideInput.archive ∘ Local.l) := (copy file).computes.second.second.second.first
  apply SideInput.marginal (src:=key file (n:=rows_)) (fun z : Item rows_ => z.1.l) (fun z => z.1.w) (fun z => (z.1.data.r z.2).edge) b
    (c.then_ (arc.reindex Sigma.fst)) read_r.first (c.then_ ((field_ 1).reindex Sigma.fst))

theorem column (b : Bool) : Words.Out (key file (n:=cols_)) (Local.w ∘ Sigma.fst)
    (fun z => z.1.r.unary (z.1.data.c z.2).edge (if b then 1 else 0)) := by
  have c := SumDispatch.source file cols_
  have arc : Computes file (SideInput.archive ∘ Local.r) := (copy file).computes.second.second.second.second
  apply SideInput.marginal (src:=key file (n:=cols_)) (fun z : Item cols_ => z.1.r) (fun z => z.1.w) (fun z => (z.1.data.c z.2).edge) b
    (c.then_ (arc.reindex Sigma.fst)) read_c.first (c.then_ ((field_ 1).reindex Sigma.fst))

theorem matrix : Computes (key file (n:=fun u : Local=>u.rows_*u.cols_)) (fun z => z.1.packet.matrix.row z.2) := by
  let sz := fun u : Local => u.rows_*u.cols_
  let ix := Item sz
  let k := key file (n:=sz)
  have ctx := (copy k).computes
  let i := fun z : ix => (finProdFinEquiv.symm z.2).1
  let j := fun z : ix => (finProdFinEquiv.symm z.2).2
  have cpos (z : ix) : 0<z.1.cols_ := Nat.zero_lt_of_lt (j z).isLt
  have n : N k (fun z : ix => z.1.cols_) := ctx.first.second.second.first.second.first
  have r_ : N k (fun z => (i z).val) := quot ctx.second n cpos
  have c_ : N k (fun z => (j z).val) := rem_ ctx.second n cpos
  let rr := fun z : ix => (⟨z.1,i z⟩ : Item rows_)
  let cc := fun z : ix => (⟨z.1,j z⟩ : Item cols_)
  have rslot := ((ctx.first.both r_).then_ (read_r.reindex rr)).second
  have cslot := ((ctx.first.both c_).then_ (read_c.reindex cc)).second
  let job := fun z : ix => z.1.kernel (i z) (j z)
  have local_ := ctx.first.second.first
  have fp (h : Fin 2) := ctx.first.then_ ((fpar h).reindex Sigma.fst)
  have vals : Computes k (Kernel.Job.file ∘ job) := ctx.first.first.both
    ((fp 0).both ((fp 1).both (rslot.both (cslot.both (constant k []).computes))))
  exact vals.then_ (Kernel.Job.ordinary.computes.reindex job)

theorem prepared : Computes file (fun u => u.packet.input.source) := by
  have rr := SumDispatch.source file rows_
  have cc := SumDispatch.source file cols_
  have rv (i : Fin 4) := rr.then_ ((field_ i).reindex Sigma.fst)
  have cv (i : Fin 4) := cc.then_ ((field_ i).reindex Sigma.fst)
  have initial := as_element _ _ _ (rv 0) (rv 1) (row false)
  have diff := Words.arithmetic (key file (n:=rows_)) _ _ _ .sub (row true) (row false)
  have delta_ := as_element _ _ _ (rv 0) (rv 1) diff
  have cols (b : Bool) := as_element _ _ _ (cv 0) (cv 1) (column b)
  let ctx := (copy file).computes.second.second.first
  apply DensePacketRing.prepared packet (field_ 0) (field_ 1) (const _ 1) ctx.first ctx.second.first initial _ cols matrix
  apply delta_.congr
  intro z
  apply congrArg (NativeDfsLeaf.RingFiles.block z.1.s z.1.w 1)
  exact Int.cast_sub _ _

end Local
end Paper7.DenseCreation
#print axioms Paper7.DenseCreation.Local.matrix
#print axioms Paper7.DenseCreation.Local.prepared
