import Paper7.NativeDfsArchiveBook
/-! The new frame is physically annotated with its own true key
and appended to the existing file. It can be looked up even after
descendants have appended unrelated creation records. -/
noncomputable section
namespace Paper7.NativeDfsControl.Archive
open NativeDfsControl.Files NativeDfsControl.Parts NativeDfsNetwork.Directory.Creation.Assemble
open NativeBinary NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation
open scoped Classical
attribute [local instance] Classical.propDecidable

def stamped (key data:Span k):Plan k:=
  times data.size (.seq key.up.copy_ (put (.read (data.start.up.plus index))))

theorem annotated {α:Type u} (key data:α→List Bool):Prints (fun i=>pair (key i) (data i)) (fun i=>stamp (key i) (data i)):=by
  apply primitive _ _ (tagged source (stamped (first source) (second source)));intro i
  let x:=pair (key i) (data i);let n:=x.length
  let v:=extend (fun _:Fin 1=>n) (key i).length
  let m:=memory x;let F:=first source;let S:=second source
  have h:=pair_within (original x) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (stamped F S)
  have d:S.size.eval v=(data i).length:=h.2.2.length_;have room:S.start.eval v+(data i).length≤n:=h.2.2.room
  apply h.1.trans
  rw [stamped,repeat_ _ _ _ _ _ _ (by rw [d];omega),d]
  let f:=fun j:Fin (data i).length=>(data i).get j
  have data_:List.ofFn f=data i:=List.ofFn_get _
  rw [←List.map_coe_finRange (data i).length,List.flatMap_map]
  have eq:(data i)=(List.finRange (data i).length).map f:=by symm;apply List.ext_getElem <;>simp [f]
  unfold stamp;conv_rhs=>rw [eq,List.flatMap_map]
  apply List.flatMap_congr;intro j _
  have left:Has F.up (extend v j.val) m n (key i):=h.2.1.lift j.val
  have index_: (S.start.up.plus index).eval (extend v j.val)=S.start.eval v+j.val:=by change S.start.up.eval _+index.eval _=_;rw [Term.lifted,index_value]
  have bits_:=view_field m (S.start.eval v) (data i).length f (h.2.2.view_.trans data_.symm) j
  have b:(Rel.read (S.start.up.plus index)).holds (extend v j.val) m (n+1)↔f j=true:=by
    change ( _<n+1 ∧ m _=true)↔_;rw [index_,and_iff_right (by have:=j.isLt;omega),bits_]
  change text_ _ _ _ _ _++text_ _ _ _ _ _=key i++[f j]
  rw [(left.raise (Nat.le_succ _)).copied (n+1) (by have:=left.room;omega),one_,determined _ _ b]

theorem append_frame {α:Type u} {s:α→Word} (B:α→ℕ) (fs:(i:α)→List (Frame (B i))) (k:(i:α)→Key (B i)) (d:α→Word)
    (prior:Prints s (fun i=>book (fs i))) (select_:Prints s (fun i=>List.ofFn (k i))) (val:Prints s d):
    Prints s (fun i=>book (fs i++[(k i,d i)])):=by
  apply (prior.append ((select_.both val).then_ (annotated _ _))).congr;intro i;simp [book]

end Paper7.NativeDfsControl.Archive
#print axioms Paper7.NativeDfsControl.Archive.append_frame
