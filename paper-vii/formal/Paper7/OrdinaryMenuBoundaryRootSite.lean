import Paper7.OrdinaryMenuBoundaryPrepared
import Paper7.OrdinaryMenuRootSite

/-! The root schedule with its actual positive-only physical incidence.
The input directory is the original supplied formula. The two layouts
have the same numerical edge count at the printed schedule. The rows,
columns and endpoint maps below are those of the positive-only layout. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
open LiteralFiles LiteralFiles.Layout SourceSeats SourceFormula SourceHost NativeNetwork NativePackets
open CNFCloning NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original NativeDfsNetwork.PacketPorts OrdinaryMenuProbe
open NativePublicNumbers CircuitEncoding.Code PermissionModulusSchedule
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
variable {δ : ℕ}
abbrev Job := RootJob δ
abbrev raw := RootJob.raw (δ:=δ)
def physical (j : Job (δ:=δ)) (three : 3≤δ) (d : Probe.Data) (t : FinitePrecision.Word (ar j.l.p+1)) : Physical :=
  ⟨j.l.p,j.l.pos,Literal.scarcity j.l.p δ three
    (fun x=>(NormalBarrier.CircuitOrdinary.occurrences_card j.l.p.F x).symm.trans_le (j.small x)) j.cut,d,t⟩
def geometry (j : Job (δ:=δ)) (three : 3≤δ) : Physical :=
  physical j three ⟨j.l.scale,1,1,0,Nat.two_pow_pos _⟩ 0
theorem copy_count (j : Job (δ:=δ)) : copies_ j.l.p=2*j.l.b := by
  have eq_:=split_size j.l.p j.cut
  change copies_ j.l.p*4*2^j.l.a=2*(j.l.b*4*2^j.l.a) at eq_
  apply Nat.eq_of_mul_eq_mul_right (show 0<4*2^j.l.a by positivity)
  simpa only [Nat.mul_assoc] using eq_
theorem mass (j : Job (δ:=δ)) (three : 3≤δ) : (geometry j three).obj.m=j.l.M :=
  congrArg (fun k=>(seats j.l.a 64 k).n) (copy_count j)

variable (three : 3≤δ)
abbrev obj (j : Job (δ:=δ)) := (geometry j three).obj
def left (j : Job (δ:=δ)) (i : Fin (obj three j).m) :=
  (obj three j).lefts.symm ((obj three j).N.left ((obj three j).edges i))
def right (j : Job (δ:=δ)) (i : Fin (obj three j).m) :=
  (obj three j).rights.symm ((obj three j).N.right ((obj three j).edges i))
theorem lx (j : Job (δ:=δ)) (v : Fin (obj three j).v) :
    Fintype.card {i//left three j i=v}≤δ := by
  let n:=geometry j three
  let e : {i//left three j i=v}≃Physical.Left n (n.obj.lefts v) :=
    n.obj.edges.subtypeEquiv (fun _=>n.obj.lefts.symm.apply_eq_iff_eq_symm_apply)
  exact (Fintype.card_congr e).trans_le (Physical.left_degree n δ three j.small _)
theorem ry (j : Job (δ:=δ)) (v : Fin (obj three j).c) :
    Fintype.card {i//right three j i=v}=2 := by
  let n:=geometry j three
  let e : {i//right three j i=v}≃Physical.Right n (n.obj.rights v) :=
    n.obj.edges.subtypeEquiv (fun _=>n.obj.rights.symm.apply_eq_iff_eq_symm_apply)
  exact (Fintype.card_congr e).trans (Physical.right_degree n _)
def edge (j : Job (δ:=δ)) : Fin j.l.M ≃ Fin (obj three j).m := finCongr (mass j three).symm
def lxName (j : Job (δ:=δ)) (i : Fin j.l.M) := left three j (edge three j i)
def ryName (j : Job (δ:=δ)) (i : Fin j.l.M) := right three j (edge three j i)
theorem lx_count (j : Job (δ:=δ)) (v : Fin (obj three j).v) :
    Fintype.card {i//lxName three j i=v}≤δ := by
  let e := (edge three j).subtypeEquiv (p:=fun i=>lxName three j i=v)
    (q:=fun i=>left three j i=v) (fun _=>Iff.rfl)
  exact (Fintype.card_congr e).trans_le (lx three j v)
theorem ry_count (j : Job (δ:=δ)) (v : Fin (obj three j).c) :
    Fintype.card {i//ryName three j i=v}=2 := by
  let e := (edge three j).subtypeEquiv (p:=fun i=>ryName three j i=v)
    (q:=fun i=>right three j i=v) (fun _=>Iff.rfl)
  exact (Fintype.card_congr e).trans (ry three j v)
def graph (j : Job (δ:=δ)) : OriginalGraph where
  E:=j.l.M
  V:=(obj three j).v
  H:=(obj three j).c
  x:=lxName three j
  y:=ryName three j
  Y:=fun _=>false
  X:=fun _=>false
  s:=j.l.scale
  delta:=1
  p:=j.l.p.n+1
  ell:=1
  descriptor:=LiteralFiles.source j.l.p
def site (j : Job (δ:=δ)) : ActiveSite where
  scale:=j.l.scale
  delta:=1
  depth:=0
  pos:=by decide
  large:=by simpa only [Nat.div_one] using (active_widths j.l δ j.cut).1
  E:=j.l.M
  V:=(obj three j).v
  H:=(obj three j).c
  x:=lxName three j
  y:=ryName three j
  Y:=fun _=>false
  X:=fun _=>false
  active:=by simpa only [Nat.div_one] using (active_widths j.l δ j.cut).2.1
  left:=fun v=>(lx_count three j v).trans (degree_bound j.l δ j.big)
  right:=fun v=>(ry_count three j v).trans_le ((show 2≤δ by omega).trans (degree_bound j.l δ j.big))
def parent (j : Job (δ:=δ)) : Parent :=
  ⟨site three j,(graph three j).p,1,(graph three j).V+(graph three j).H,(graph three j).E,
    fun i=>(0,i),(graph three j).archive⟩
theorem exponent (j : Job (δ:=δ)) : (site three j).a=j.l.a:=j.exponent three
theorem depth (j : Job (δ:=δ)) : (parent three j).u=lam j.l.p/131072:=j.depth_ three
def live (j : Job (δ:=δ)) : Recovery.Live :=
  ⟨parent three j,Nat.zero_lt_succ _,by
    rw [depth]
    have p:=j.l.pos
    change 0<2*(lam j.l.p/131072) at p
    omega⟩
theorem geometry_file : Prints raw (fun j:Job (δ:=δ)=>(geometry j three).raw) := by
  let S:=raw (δ:=δ)
  let f:=fun j:Job (δ:=δ)=>j.l
  have data_ : Prints S (fun j=>(geometry j three).d.source) := by
    apply tuple_written
    intro i
    fin_cases i
    · exact LiteralFiles.Layout.measure.reindex f
    · exact constant S (tally 1)
    · exact constant S (tally 1)
    · exact constant S []
  have origin:Num S (fun j=>(geometry j three).t.val):=by
    apply (constant S []).congr
    intro j
    change []=tally (0:FinitePrecision.Word (ar j.l.p+1)).val
    simp only [ZMod.val_zero,tally,List.replicate_zero]
  exact (copy S).both (data_.both origin)
theorem widths : Num raw (fun j:Job (δ:=δ)=>(obj three j).v) ∧
    Num raw (fun j:Job (δ:=δ)=>(obj three j).c) ∧ Num raw (fun j:Job (δ:=δ)=>(obj three j).m) :=
  ⟨(geometry_file three).then_ (Physical.widths.1.reindex (fun j=>geometry j three)),
    (geometry_file three).then_ (Physical.widths.2.1.reindex (fun j=>geometry j three)),
    (geometry_file three).then_ (Physical.widths.2.2.reindex (fun j=>geometry j three))⟩

end Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.mass
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.lx
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.site
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.geometry_file
