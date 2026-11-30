import Paper7.DNNFExplicitNativeMarkerPoint

/-! The signed marker row has a public mixed-radix inverse. Successive
real quotients recover both page words, the batch group, the component
slot and both orbit words along with the physical side. -/
namespace Paper7.DNNF.Explicit.CanonicalHost.MarkerPoint
open MarkerBatch SourceSeats NativeMarker
open PermissionBareSegmentAddress (divide_pair name)

structure Digits (α:Type) where
  side:α
  dest:α
  mask:α
  slot:α
  group:α
  row:α
  col:α

def separate (y W g t:ℕ):Digits ℕ:=
  let whole:=y/2;let u:=whole/t;let v:=u/t;let block:=v/t;let page:=block/g
  ⟨y%2,whole%t,u%t,v%t,block%g,page%W,page/W⟩

theorem digits (N:ℕ) (p:Point (a N) (h N)):
    separate (idx N (wire p)).val (W N) (h N) (T N)=
      ⟨(wire p).2.toNat,(vectorNum (a N) (zeroWord p)).val,(vectorNum (a N) p.mask).val,p.slot.val,
        p.group.val,name p.page.1,name p.page.2⟩:=by
  let tick:=T N;let width:=W N;let group:=h N
  let d:=(vectorNum (a N) (zeroWord p)).val;let b:=(vectorNum (a N) p.mask).val
  let x:=p.slot.val;let s:=(wire p).2.toNat
  let packet:=name p.page.2*width+name p.page.1;let block:=packet*group+p.group.val
  let base:=((block*tick+x)*tick+b)*tick+d
  have sem:(idx N (wire p)).val=base*2+s:=by rw [numbered,unit_num];unfold base block packet width group tick d b x s T NativeMarker.tuple PermissionBareSegmentAddress.name;rw [←width_at];ring
  have rs:=divide_pair base 2 s (by cases eq:(wire p).2 <;>simp [s,eq])
  have rd:=divide_pair ((block*tick+x)*tick+b) tick d (vectorNum _ (zeroWord p)).isLt
  have rb:=divide_pair (block*tick+x) tick b (vectorNum _ p.mask).isLt
  have rx:=divide_pair block tick x p.slot.isLt
  have rg:=divide_pair packet group p.group.val p.group.isLt
  have rp:=divide_pair (name p.page.2) width (name p.page.1) ((finFunctionFinEquiv p.page.1).isLt.trans_eq (width_at N))
  rw [sem];unfold separate
  change (Digits.mk ((base*2+s)%2) (((base*2+s)/2)%tick) ((((base*2+s)/2)/tick)%tick)
    (((((base*2+s)/2)/tick)/tick)%tick) ((((((base*2+s)/2)/tick)/tick)/tick)%group)
    (((((((base*2+s)/2)/tick)/tick)/tick)/group)%width) (((((((base*2+s)/2)/tick)/tick)/tick)/group)/width))=_
  rw [rs.1,rs.2,show base%tick=d from rd.2,show base/tick=(block*tick+x)*tick+b from rd.1,
    rb.1,rb.2,rx.1,rx.2,show block%group=p.group.val from rg.2,show block/group=packet from rg.1,
    show packet%width=name p.page.1 from rp.2,show packet/width=name p.page.2 from rp.1]

theorem copy_base (N:ℕ):NativeLayout.half N*4=2*h N*(T N)*(T N):=by
  have h:=OrdinaryMenu.marker_balance (a N) (CanonicalHost.h N) (by unfold a;omega)
  have n:Fintype.card (Batch (a N))=batchSize (a N):=(Fintype.card_congr (batchNum (a N))).trans (Fintype.card_fin _)
  rw [n] at h
  change OrdinaryMenu.baselineQuarter (a N) (CanonicalHost.h N)*4=_
  exact h.trans (by unfold batchSize T;ring)

end Paper7.DNNF.Explicit.CanonicalHost.MarkerPoint
#print axioms Paper7.DNNF.Explicit.CanonicalHost.MarkerPoint.digits
