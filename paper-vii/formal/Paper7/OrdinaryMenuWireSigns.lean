import Paper7.OrdinaryMenuBaselineOrdinals

/-! On an original wire, read the sign of that occurrence in the indexed
CNF. A baseline unit has positive sign. A marker uses its actual packet
representative after the two records of the column have been paired. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
open SourceSeats SourceFormula SourceFilling SourceHost NativeNetwork NativePackets MarkerBatch MarkerHost
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open CNFCloning
open scoped Classical
attribute [local irreducible] Prints Computes
namespace WireSigns
def baseBit(q:Layout):q.baseGraph_.E→Bool
  | .inl (p,_) => q.p.F[p.1][p.2].2
  | .inr _ => true
def bit(q:Layout):(MarkerHost.host q.baseGraph_ (MarkedSeats.blocks q.a 64 q.h) q.a).E→Bool
  | .inl v => baseBit q v
  | .inr v => MarkerHost.polarity v.1

theorem original_at(q:Layout)(z:q.baseGraph_.E):
    let n:=((baselineNames q.p).name.symm z).val
    baseBit q z=if h:n<M0 q.p then (literal (lookupLit ⟨q.p,⟨n,h⟩⟩)).value.2 else true:=by
  rcases z with ⟨p,b⟩|v
  · let j:=(places q.p).name.symm p
    have val_:((baselineNames q.p).name.symm (.inl (p,b))).val=b.toNat+2*j.val:=baseOriginal q.p p b
    have inside:b.toNat+2*j.val<M0 q.p:=by
      have r:j.val<length_ q.p:=j.isLt
      cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> unfold M0 <;>omega
    have div_:(b.toNat+2*j.val)/2=j.val:=by
      cases b <;>simp only [Bool.toNat_false,Bool.toNat_true] <;>omega
    dsimp only
    have hit:((baselineNames q.p).name.symm (.inl (p,b))).val<M0 q.p:=val_ ▸ inside
    rw [dif_pos hit]
    let i:Fin (length_ q.p):=(lookupLit ⟨q.p,⟨_,hit⟩⟩).2
    have same:i=j:=Fin.ext (by change ((baselineNames q.p).name.symm (.inl (p,b))).val/2=j.val;rw [val_,div_])
    have exactPos:(places q.p).name i=p:=by rw [same];exact (places q.p).name.apply_symm_apply p
    change q.p.F[p.1][p.2].2=q.p.F[((places q.p).name i).1][((places q.p).name i).2].2
    exact congrArg (fun p:Position q.p.F=>q.p.F[p.1][p.2].2) exactPos.symm
  · dsimp only
    have eq_:((baselineNames q.p).name.symm (.inr v)).val=M0 q.p+_:=rfl
    rw [dif_neg (show ¬((baselineNames q.p).name.symm (.inr v)).val<M0 q.p by rw [eq_];omega)];rfl

theorem baseline_file:Flag (site∘(Subtype.val:Old→Site)) (fun v=>baseBit v.val.1 (baseSlot v).packed):=by
  let S:=site∘(Subtype.val:Old→Site)
  let p:=fun v:Old=>v.val.1.p
  let source_:Prints S (source∘p):=((copy site).first).reindex Subtype.val
  let width_:Num S (fun v=>M0 (p v)):=source_.then_ (wires_.reindex p)
  let pred:=fun v:Old=>decide ((baseSlot v).rawID.val<M0 (p v))
  apply chooseOn S _ pred (Capped.totalize (lt_ baseline.computes width_.computes))
  · let A:={v:Old//pred v=true}
    let t:=fun v:A=>v.val
    let e(v:A):End:=⟨p v.val,⟨(baseSlot v.val).rawID.val,of_decide_eq_true v.property⟩⟩
    have file:Prints (S∘t) (half∘e):=(source_.both baseline).reindex t
    apply (file.then_ ((pointer.then_ (polarity.reindex lookupLit)).reindex e)).congr
    intro v;apply congrArg (fun z:Bool=>[z]);exact ((original_at v.val.val.1 (baseSlot v.val).packed).trans
      (dif_pos (of_decide_eq_true v.property))).symm
  · apply (constant _ [true]).congr;intro v;apply congrArg (fun z:Bool=>[z])
    exact ((original_at v.val.val.1 (baseSlot v.val).packed).trans (dif_neg (of_decide_eq_false v.property))).symm

theorem marker_bit {a K:ℕ}(k:Fin K)(x:Fin (2^a))(b:Vec a)(g:Pkt a):
    MarkerHost.polarity (port k x (b,g)).1=
      if decide (ell (encode x) b g=0) then decide (g.1.val=0) else decide (g.1.val=1):=by
  rw [MarkerNames.pin]
  change decide ((component (encode x) b g).1=0)=_
  rcases bit_cases g.1 with h|h <;> by_cases d:ell (encode x) b g=0
  all_goals simp [component,d,h,u]
  all_goals decide

theorem marker_file:Flag (site∘(Subtype.val:New→Site)) (fun v=>MarkerHost.polarity (SeatFiles.Split.markedPort (mark v)).1):=by
  let S:=site∘(Subtype.val:New→Site)
  let f:=fun v:New=>SeatFiles.Split.flags (mark v)
  let raw_:Prints S (MarkerFiles.Input.file∘f):=
    (unpack.reindex Subtype.val).then_ (SeatFiles.Split.flag_data.reindex mark)
  have g:=raw_.then_ (((copy MarkerFiles.Input.file).second.second.second.first).reindex f)
  have out:=NativeDfsLeaf.MaskFile.choose (raw_.then_ (MarkerFiles.Input.endBit.reindex f))
    (Capped.totalize (equals g.computes (const S 0))) (Capped.totalize (equals g.computes (const S 1)))
  apply out.congr
  intro v
  let p:=mark v
  let pos:=p.val.z.2
  let b:=(SeatFiles.Split.batch p).2.1
  let g:=(SeatFiles.Split.batch p).2.2
  let k:=(MarkedSeats.key p.val.a 64 p.val.h).symm (p.val.z.1.1,(SeatFiles.Split.batch p).1)
  change (if decide (ell (MarkerBatch.encode pos) b g=0) then [decide (g.1.val=0)] else [decide (g.1.val=1)])=
    [MarkerHost.polarity (MarkerHost.port k pos (b,g)).1]
  rw [marker_bit]
  split <;>rfl

theorem physical:Flag site (fun v=>bit v.1 (actualWire v)):=by
  apply chooseOn site _ basic unmarked
  · apply baseline_file.congr
    intro v
    exact congrArg (fun z=>[bit v.val.1 z]) (old_wire v).symm
  · apply marker_file.congr
    intro v
    exact congrArg (fun z=>[bit v.val.1 z]) (signed_wire v).symm
end WireSigns
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.WireSigns.original_at
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.WireSigns.physical
