import Paper7.OrdinaryMenuRootDigits

/-! Consume precisely the ordered Boolean answer vector. The reader uses
zero at each omitted low digit and computes the exact prefix-sum address
of each high digit in the single submitted list. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original OrdinaryMenuDecode
open NativeDfsLeaf PermissionModulusSchedule PermissionJetRingRegisters
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
variable {δ:ℕ} (three:3≤δ)
def answers(j:RootJob δ):=List.ofFn (fun i:Fin (volume three j)=>(demand three ⟨j,i⟩).answer)
def medium(j:RootJob δ):=pair j.raw (answers three j)
def midPoint:=indexed (medium (δ:=δ) three) (many three)
def midProbe:=indexed (midPoint (δ:=δ) three) (probes three)
def midCoord:=indexed (midProbe (δ:=δ) three) (fun q=>fieldN q.1.1)
def midBit:=indexed (midCoord (δ:=δ) three) (fun q=>nominal three q.1.1)
def serialOf(q:Group (δ:=δ) three):Serial three:=
  ⟨q.1.1,SigmaFiles.pos (many three) (per three) q⟩
theorem roundtrip(q:Group (δ:=δ) three):blockOf three (serialOf three q)=q:=by
  rcases q with ⟨⟨j,i⟩,k⟩
  let p:((v:Fin (many three j))×Fin (per three j v)):=⟨i,k⟩
  let rebuild:((v:Fin (many three j))×Fin (per three j v))→Group three:=fun z=>⟨⟨j,z.1⟩,z.2⟩
  exact congrArg rebuild ((finSigmaFinEquiv (n:=per three j)).symm_apply_apply p)

def chosen(q:Bit_ (δ:=δ) three):Bool:=decide (q.2.val<cutoff_ q.1.1.1.1)
abbrev High_:={q:Bit_ (δ:=δ) three//chosen three q=false}
def member_(z:High_ three):Group three:=
  let q:=z.val
  have h:cutoff_ q.1.1.1.1≤q.2.val:=Nat.le_of_not_gt (of_decide_eq_false z.property)
  let digit:Fin (high three q.1.1.1):=⟨q.2.val-cutoff_ q.1.1.1.1,by
    have d:q.2.val<nominal three q.1.1.1:=q.2.isLt
    exact Nat.sub_lt_sub_right h d⟩
  ⟨q.1.1.1,finProdFinEquiv (finProdFinEquiv (q.1.1.2,q.1.2),digit)⟩
theorem rowOf(z:High_ (δ:=δ) three):rowPair three (member_ three z)=(z.val.1.1.2,z.val.1.2):=by
  simp only [rowPair,localPair,member_,Equiv.symm_apply_apply]
theorem digitOf(z:High_ (δ:=δ) three):(localPair three (member_ three z)).2.val+cutoff_ z.val.1.1.1.1=z.val.2.val:=by
  simp only [localPair,member_,Equiv.symm_apply_apply]
  have h:=of_decide_eq_false z.property;change ¬_<_ at h;omega

theorem actual_word(q:Group (δ:=δ) three):
    let z:=hit three q
    WeightedPaths.coord Native.Bounded.domain z.c z.value=
      valueWord three ⟨activeProbe three q,(rowPair three q).2⟩:=by
  let x:=q.1.1;let t:=ticket three (activeProbe three q);let g:=x.grid three
  change array g.f g.hm g.deg _ 0 (rowPair three q).2.val=array g.f g.hm g.deg _ 0 (rowPair three q).2.val
  exact congrArg (fun v=>array g.f g.hm g.deg v 0 (rowPair three q).2.val) (x.value three t).symm

theorem meaning(z:High_ (δ:=δ) three):(demand three (serialOf three (member_ three z))).answer=bit_ three z.val:=by
  rw [demand,roundtrip]
  change (WeightedPaths.coord _ _ _).val.testBit _=_
  rw [actual_word]
  change (valueWord three ⟨⟨z.val.1.1.1,(rowPair three (member_ three z)).1⟩,
    (rowPair three (member_ three z)).2⟩).val.testBit
    ((localPair three (member_ three z)).2.val+cutoff_ z.val.1.1.1.1)=_
  rw [rowOf,digitOf];rfl

theorem rawPoint:Prints (midPoint (δ:=δ) three) (pointFile three):=
  (copy _).first.first.both (copy _).second
theorem rawProbe:Prints (midProbe (δ:=δ) three) (siteProbe three):=
  ((copy _).first.then_ ((rawPoint three).reindex Sigma.fst)).both (copy _).second

theorem index_media:Prints (midBit (δ:=δ) three∘Subtype.val) (groupSrc three∘member_ three):=by
  let S:=midBit (δ:=δ) three;let read:=copy S
  let point_:=read.first.first.first.then_ ((rawPoint three).reindex (fun q:Bit_ three=>q.1.1.1))
  let job:=fun q:Bit_ three=>q.1.1.1.1
  let cut:=read.first.first.first.first.first.then_ (cutoff_file.reindex job)
  let e:=read.first.first.first.first.first.then_ (field_size.reindex job)
  let h:=point_.then_ ((high_file three).reindex (fun q:Bit_ three=>q.1.1.1))
  let inner:=plus read.first.second.computes (mul e.computes read.first.first.second.computes)
  let outer:=Capped.totalize (plus (minus read.second.computes cut.computes) (mul h.computes inner))
  exact (point_.both outer).reindex Subtype.val

private theorem indexed_answer (j:RootJob δ) (k:Fin (volume three j)):
    ((answers three j)[k.val]?).getD false=(demand three ⟨j,k⟩).answer:=by
  simp only [answers,List.getElem?_ofFn,dif_pos k.isLt,Option.getD_some]

attribute [local irreducible] answers demand bit_ in
theorem restored:Flag (midBit (δ:=δ) three) (bit_ three):=by
  let S:=midBit (δ:=δ) three;let r:=copy S
  let j:=fun q:Bit_ three=>q.1.1.1.1
  let c:=r.first.first.first.first.first.then_ (cutoff_file.reindex j)
  let small:=Capped.totalize (lt_ r.second.computes c.computes)
  apply chooseOn S _ (chosen three) small
  · apply (constant _ [false]).congr
    intro q;exact congrArg (fun b:Bool=>[b]) (low three q.val (of_decide_eq_true q.property)).symm
  · let f:=fun z:High_ three=>z.val.1.1.1.1
    have pre:=index_media three
    let index:=pre.then_ ((SigmaFiles.address raw (many three) (per three) (slots_file three)).reindex (member_ three))
    let data:Prints (S∘Subtype.val) (answers three∘f):=r.first.first.first.first.second.reindex Subtype.val
    apply (at_bit data index).congr
    intro z
    exact congrArg (fun b:Bool=>[b]) ((indexed_answer three (f z) (serialOf three (member_ three z)).2).trans
      (meaning three z))
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.restored
