import Paper7.OrdinaryMenuBoundaryCompact
import Paper7.OrdinaryMenuBoundaryRootModulus
import Paper7.OrdinaryMenuDigitWindows
import Paper7.OrdinaryMenuRootPoints

/-! The nonadaptive positive-only question list uses the true field,
width and probe count read from the positive parent on every retained
point. Its consecutive coordinates begin at the prescribed M/(4L). -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
open NormalBarrier.QuotientRecovery
open LiteralFiles LiteralFiles.Layout NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical MainUniform.Numbers NativeDfsActive NativeDfsActive.History
open NativeDfsLagrange.Original OrdinaryMenuProbe NativePublicNumbers PermissionModulusSchedule
open OrdinaryMenuDecode DigitWindows
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
variable {δ:ℕ} (three:3≤δ)
abbrev Place := RootJob.Place (δ:=δ) three
def node (q:Place three) : NodePoint := ⟨parent three q.1,RootJob.point three q⟩
theorem node_file : Prints (RootJob.pointFile (δ:=δ) three) (NodePoint.file∘node three) :=
  ((copy _).first.then_ ((parent_file three).reindex Sigma.fst)).both (RootJob.point_number three)
def shape : Shape (Job (δ:=δ)) where
  source:=raw
  nodes:=RootJob.many three
  probes:=fun q=>(node three q).sheet 8
  basis:=fun j=>degree j.l.scale
  cut:=cut
  width:=fun q=>(node three q).sheet 7
  nonempty:=fun j=>(PermissionModulusSchedule.capacity j.l.scale).2.2.1
theorem cut_file : Num (raw (δ:=δ)) cut := by
  let s:=raw (δ:=δ)
  let geom:=fun j:Job (δ:=δ)=>j.l
  have den : Num s (fun j=>4*2^j.l.a):=Capped.totalize
    (mul (const s 4) (length_file.reindex (fun j:Job (δ:=δ)=>j.l.p)).computes)
  exact Capped.totalize (quot (LiteralFiles.Layout.cells.reindex geom).computes den.computes (fun _=>by positivity))
def programs : (shape (δ:=δ) three).Programs where
  nodes:=RootJob.cardinal_ three
  probes:=(node_file three).then_ ((NodePoint.field 8).reindex (node three))
  basis:=(geometry_file three).then_ (Physical.ext.reindex (fun j:Job (δ:=δ)=>geometry j three))
  cut:=cut_file
  width:=(node_file three).then_ ((NodePoint.field 7).reindex (node three))
def hit (q:(shape three).Group) : Address δ three where
  job:=q.1.1
  point:=RootJob.point three q.1
  probe:=((shape three).row q).1
  coordinate:=((shape three).row q).2
  digit:=(shape three).digit q
  high:=Nat.le_add_left _ _
def questions (j:Job (δ:=δ)) := (shape three).asks (fun q=>(hit three q).compact) j
def reply (q:(shape three).Group) := (hit three q).ask.answer
def answers (j:Job (δ:=δ)) := (shape three).asks (reply three) j
theorem compact_files : Prints (shape three).group (fun q=>(hit three q).compact) := by
  let s:=copy (shape three).group
  obtain ⟨j,k,b⟩:=(programs three).parts
  have t:=s.first.then_ ((RootJob.point_number three).reindex Sigma.fst)
  exact ((s.first.first.both t).both j).both (k.both b)
theorem issued : Prints (raw (δ:=δ)) (fun j=>FoldFiles.frames (questions three j)) :=
  (programs three).questions _ (compact_files three)
theorem correct {L:Files.Word→Bool} (yes:∀q:Address δ three,L q.compact=q.ask.answer) (j:Job (δ:=δ)) :
    (questions three j).map L=answers three j := by
  change (List.ofFn _).map L=List.ofFn _
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext (fun i=>yes (hit three ((shape three).atSerial ⟨j,i⟩))))

theorem count_bound (j:Job (δ:=δ)) (W:ℕ) (lim:∀i:Fin ((shape three).nodes j),(shape three).width ⟨j,i⟩≤W) :
    (questions three j).length≤(2*2^(site three j).a)*(j.l.M*(2^((site three j).a+1)-1)+1)*
      degree j.l.scale*W := by
  let B:=j.l.M*(2^((site three j).a+1)-1)+1
  have nodes:(shape three).nodes j≤2*2^(site three j).a:=by
    apply (List.length_filter_le ..).trans
    rw [List.length_finRange,pow_succ']
    rfl
  have local_ (i:Fin ((shape three).nodes j)) : (shape three).per j i≤B*degree j.l.scale*W:=by
    let q:Place three:=⟨j,i⟩
    have n:(shape three).probes q=B:=by
      apply ((grid three j).slots (RootJob.point three q)).symm.trans
      rw [(grid three j).wires_eq]
      rfl
    change (shape three).probes q*degree j.l.scale*((shape three).width q-(shape three).cut j)≤_
    rw [n]
    exact Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans (lim i))
  change (List.ofFn _).length≤_
  rw [List.length_ofFn]
  refine (Finset.sum_le_sum (fun i _=>local_ i)).trans ?_
  simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
  exact (Nat.mul_le_mul_right _ nodes).trans_eq (by simp only [B,Nat.mul_assoc])
end Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.issued
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.correct
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.count_bound
