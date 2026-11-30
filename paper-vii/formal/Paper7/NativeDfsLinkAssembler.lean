import Paper7.NativeDfsRestrictedParts
import Paper7.NativeDfsCreationNames

/-! Normalize the actual chooser links against the live saved
directory. The number of vertices is recovered from the exact extent
of the reference buffer and its positive row stride. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.Creation.Assemble
open NativeDfsControl.Parts NativeDfsNetwork.Directory.File.Named NativeMoment NativeBinary
open NativePhysicalSlots.File NativePhysicalSlots.Stream CircuitLanguages CircuitLanguages.Preparation Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open CircuitEncoding.Code

def matchRows (stride n:Term k):Rel (k+1):=
  .pure_ (.eq (stride.up.times index) n.up)
def many (b u B depth W:Term k) (geo links parent:Span k):Plan k:=
  let stride:=W.plus (.constant 1)
  select_ (matchRows stride links.size)
    (paired geo.up.copy_ (times index (cell b.up.up u.up.up B.up.up depth.up.up parent.start.up.up links.start.up.up W.up.up index)))

structure Instance where
  W:ℕ
  B:ℕ
  depth:ℕ
  P:ℕ
  n:ℕ
  geo:List Bool
  r:ℕ→Ref
  p:ℕ→Origin

def Instance.refs (I:Instance):List Bool:=rowsOf I.W I.n I.r
def Instance.parents (I:Instance):List Bool:=savedFile I.B I.P I.p
def Instance.updated (I:Instance):List Bool:=savedFile I.B I.n (fun i=>resolve I.depth I.p (I.r i))
def Instance.result (I:Instance):List Bool:=Counter.Tagged.pairWord I.geo I.updated
def Instance.Valid (I:Instance):Prop:=
  (∀i<I.n,(I.r i).2<I.W ∧ (I.r i).2<2^I.B ∧ ((I.r i).1=false→(I.r i).2<I.P)) ∧ I.depth<2^I.B

theorem many_rows (I:Instance) (valid:I.Valid) (b u B depth W:Term k) (geo links parent:Span k) (v:Fin k→ℕ) (m:ℤ→Bool) (N C:ℕ)
    (geo_:Has geo v m N I.geo) (links_:Has links v m N I.refs) (parents:Has parent v m N I.parents)
    (sizes:B.eval v=I.B ∧ depth.eval v=I.depth ∧ W.eval v=I.W)
    (room:N<C) (lim:N<u.eval v) (grid:Powers m (b.eval v) (u.eval v) C)
    (params:2*I.B≤u.eval v ∧ I.depth≤u.eval v ∧ I.W≤u.eval v):
    text_ (u.eval v) m C (many b u B depth W geo links parent) v=I.result:=by
  let U:=u.eval v;let stride:=W.plus (.constant 1);let z:=extend v I.n
  have step_:stride.eval v=I.W+1:=congrArg (·+1) sizes.2.2
  have ls:I.refs.length=(I.W+1)*I.n:=named_length .. 
  have lv:links.size.eval v=(I.W+1)*I.n:=links_.length_.trans ls
  have nr:I.n≤(I.W+1)*I.n:=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have ns:I.n<U:=by have range_:=links_.room;dsimp only [U];omega
  have selected (j:ℕ) (_:j<U):(matchRows stride links.size).holds (extend v j) m C↔j=I.n:=by
    change (stride.up.times index).eval _=links.size.up.eval _↔_
    rw [Term.times_value,Term.lifted,Term.lifted,index_value,step_,lv]
    exact Nat.mul_right_inj (Nat.succ_ne_zero _)
  have output (i:ℕ) (inside:i<I.n):
      text_ U m C (cell b.up.up u.up.up B.up.up depth.up.up parent.start.up.up links.start.up.up W.up.up index) (extend z i)=
        pair I.B (resolve I.depth I.p (I.r i)).1 (resolve I.depth I.p (I.r i)).2:=by
    let s:=extend z i
    let ptr:=(I.r i).2
    have idFit:=valid.1 i inside
    have ar:(startAt links.start.up.up W.up.up index).eval s=links.start.eval v+(I.W+1)*i:=by
      change links.start.up.up.eval s+(index.times _).eval s=_
      simp only [s,z,Term.lifted,index_value,Term.times_value];change _+i*(W.up.up.eval (extend (extend v I.n) i)+1)=_;rw [Term.lifted,Term.lifted,sizes.2.2,Nat.mul_comm i]
    have chunk:=blocks_field (I.W+1) I.n (links.start.eval v) i (fun j=>reference (I.r j).1 I.W (I.r j).2) (fun _=>ref_length ..)
      m inside links_.view_
    have tail_:=(Nat.mul_succ (I.W+1) i).symm.le.trans (Nat.mul_le_mul_left (I.W+1) inside)
    let old:=pair I.B (I.p ptr).1 (I.p ptr).2
    have oldbuf (notFresh:(I.r i).1=false):parent.start.eval v+ptr*(2*I.B)+2*I.B≤C ∧
        view m (parent.start.eval v+ptr*(2*I.B)) (2*I.B)=old:=by
      have insideP:ptr<I.P:=idFit.2.2 notFresh
      have pos:2*I.B*ptr+2*I.B≤2*I.B*I.P:=(Nat.mul_succ (2*I.B) ptr).symm.le.trans (Nat.mul_le_mul_left _ insideP)
      have bound:parent.start.eval v+2*I.B*I.P≤N:=by simpa only [Instance.parents,saved_length] using parents.room
      rw [Nat.mul_comm ptr];refine ⟨by omega,?_⟩
      exact blocks_field (2*I.B) I.P (parent.start.eval v) ptr (fun j=>pair I.B (I.p j).1 (I.p j).2)
        (fun _=>pair_length ..) m insideP parents.view_
    have rel:=one_row b.up.up u.up.up B.up.up depth.up.up parent.start.up.up links.start.up.up W.up.up index s m C
      (I.r i).1 ptr old (by simpa only [s,z,Term.lifted] using grid)
      (by simpa only [s,z,Term.lifted,sizes.2.2] using params.2.2) (by simpa only [s,z,Term.lifted,sizes.2.2] using idFit.1)
      (by rw [ar];simpa only [s,z,Term.lifted,sizes.2.2] using chunk)
      (by rw [ar];simp only [s,z,Term.lifted,sizes.2.2];have cap:=links_.room;omega)
      (by simpa only [s,z,Term.lifted,sizes.1] using params.1)
      (by simpa only [s,z,Term.lifted,sizes.2.1] using params.2.1)
      (by simpa only [s,z,Term.lifted,sizes.2.1,sizes.1] using valid.2)
      (by simpa only [s,z,Term.lifted,sizes.1] using idFit.2.1)
      (by simpa only [s,z,Term.lifted,sizes.1] using oldbuf)
    simp only [s,z,Term.lifted,sizes.1,sizes.2.1] at rel
    apply rel.trans;unfold resolve;cases h:(I.r i).1 <;>rfl
  change text_ U m C (select_ (matchRows stride links.size) _) v=_
  rw [selected_ _ _ _ _ _ I.n v ns selected,makes_pair,repeat_ index _ U m C z (by rw [index_value];exact ns.le),index_value]
  have copy_:text_ U m C geo.up.copy_ z=I.geo:=(geo_.lift I.n|>.raise room.le).copied U (by have:=geo_.room;omega)
  rw [copy_];apply congrArg (Counter.Tagged.pairWord I.geo)
  apply List.flatMap_congr;intro i hi;exact output i (List.mem_range.mp hi)

end Paper7.NativeDfsNetwork.Directory.Creation.Assemble
#print axioms Paper7.NativeDfsNetwork.Directory.Creation.Assemble.many_rows
