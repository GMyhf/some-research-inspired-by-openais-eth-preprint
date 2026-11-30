import Paper7.DenseCheckerboardPromise
import Paper7.DenseSpecifiedOriginal
import Paper7.NativeDfsSavedRecordSize

/-! A request specifies one genuine original retained point, group,
sample and screened tuple. Its only numerical data are the shared
immutable checkerboard input. The ticket and its root are assembled
by the same machine for all legal requested positions. -/
noncomputable section
namespace Paper7.DenseGridPrice.Indexed
open NativeDfsActive.Storage Physical NativeDfsControl NativeDfsControl.Files NativeDfsActive DenseCreation DenseChild
open NativeDfsLeaf.RingFiles NativeDfsNetwork.Directory.Creation
open MainUniform MainUniform.Numbers
namespace GridInput
set_option maxHeartbeats 550000
def at_ (z:GridInput) (t:z.root.parent.points) (g:Fin 64) (i:Fin ((z.root.point t).q.sheet 8)):DenseChild.At:=
  ⟨z.root,t,g,le_rfl,by change 1<2^(originWidth _ _);apply Nat.one_lt_two_pow;exact Nat.succ_ne_zero _,i⟩
section RequestForm
attribute [local irreducible] NativeDfsActive.Visit.menu DenseChild.At.visit GridInput.at_ Root.point Root.parent
structure Request (z:GridInput) where
  t:z.root.parent.points
  g:Fin 64
  i:Fin ((z.root.point t).q.sheet 8)
  β:(z.at_ t g i).visit.menu
end RequestForm
def issued (z:GridInput) (q:Request z):DenseChild.Address:=⟨z.at_ q.t q.g q.i,q.β⟩
def brief (z:GridInput) (q:Request z):Files.Word:=
  pair (tally q.t.val.val) (pair (tally q.g.val) (pair (tally q.i.val) (z.issued q).ticket.address))
abbrev Task:=(z:GridInput)×Request z
def requestFile (x:Task):=pair x.1.file (brief x.1 x.2)
def address (x:Task):=issued x.1 x.2
def charts (x:Task):Charts (address x):=Charts.ofShape _ rfl rfl
theorem interpreted (x:Task) (v:x.1.valid):
    (charts x).left.promised ∧ (charts x).right.promised:=by
  have h:=x.1.promises v
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
theorem prepare:Computes requestFile (DenseChild.Address.source∘address):=by
  have old:Computes requestFile (Root.source∘root∘Sigma.fst):=(copy requestFile).computes.first.then_ (boot.reindex Sigma.fst)
  have fields:= (copy requestFile).computes.second
  have point_:=old.first.both fields.first
  have group_:=point_.both fields.second.first
  have visit_:=group_.both fields.second.second.first
  exact (visit_.both fields.second.second.second).both old.second
theorem child:DensePacketRing.Timed requestFile (DenseChild.Address.output∘address) (DenseChild.Address.gas∘address):=
  DensePacketRing.Timed.pre (NativeValueOracle.Capped.totalize prepare) (DenseChild.Address.machine.reindex address)
    (fun x=>(address x).gas_pos)
theorem child_value (x:Task) (v:x.1.valid):
    (address x).output=block (address x).S (address x).w 1
      ((address x).ν (NativeNetwork.contraction (charts x).nativeNet)):=
  congrArg (block _ _ 1) ((charts x).original (interpreted x v).1 (interpreted x v).2)
theorem root_scale:Small (fun z:GridInput=>z.file.length) (fun z=>scale z.w):=by
  have copy_:=((copy GridInput.file).first.first.then_ ((OriginalGraph.field 3).reindex graph)).size_bound
  simpa only [Function.comp_apply,tally,List.length_replicate] using copy_
end GridInput
end Paper7.DenseGridPrice.Indexed
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.prepare
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.child_value
