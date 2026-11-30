import Paper7.DegreeThreePlaneFrameSlots

/-! Read the two permanent endpoint names of the very edge whose
numeric slot is used by the physical state. Old slots, split slots
and all fourteen ladder slots have their full endpoint formula. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
open OuterSkeleton Numeric Numeric.Trace Numeric.ArcBank PlaneCross
open scoped Classical
variable {n m:ℕ} {T:ExactTable n m} {L:Type} {W:Wired L} {ps:List (Wired.Pair L)}
variable (s:Growing.State W ps) (P:Presentation s.net) (p:Wired.Pair L) (xs:List (Fin ps.length))
variable (F:Frame T xs.length) (old:s.net.V→Address T)
abbrev output (e:(Growing.add s p xs).net.E):Address T×Address T:=prior (Growing.add s p xs) (F.vertex s P p xs old) e
theorem names (e:(Growing.add s p xs).net.E):
    Prod.map (F.name P old) (F.name P old) (ends (Phase.next s P p xs).code ((Phase.next s P p xs).view.e e))=
    output s P p xs F old e:=by
  apply Prod.ext
  · exact congrArg (F.name P old) ((Phase.next s P p xs).view.src e)
  · exact congrArg (F.name P old) ((Phase.next s P p xs).view.dst e)

theorem saved (e:(Growing.add s p xs).net.E) (f:s.net.E) (slot:(Phase.next s P p xs).view.e e=P.view.e f):
    output s P p xs F old e=prior s old f:=by
  rw [←names,slot]
  let tr:=Trace.tracks (Phase.a s p) (Phase.seg s xs)
  let C:=deckCode (allCode P.view) tr (Phase.seg s xs).length
  have cap:P.view.e f<C.m:=by rw [show C.m=P.code.m+4*(Phase.seg s xs).length from deck_slots _ _ _];have:=P.view.e_lt f;omega
  change Prod.map _ _ (ends (compileCode C _) (P.view.e f))=_
  rw [line_old _ _ _ cap,deck_old (allCode P.view) tr _ _ (P.view.e_lt f)]
  change Prod.map _ _ (ends P.code (P.view.e f))=_
  rw [host_eq];exact F.host_end P old f

theorem cut_read (no:xs.Nodup) (z:Fin xs.length) (r:Fin 4) (exit_:Bool):
    Prod.map (F.name P old) (F.name P old)
      (ends (Phase.next s P p xs).code (splitName P.code.m (4*z.val+r.val) exit_))=
    oldCut s xs F old z r exit_:=by
  let i:=Four.index xs (cell s) z r
  let k:=(Phase.seg s xs).length;let tr:=Trace.tracks (Phase.a s p) (Phase.seg s xs)
  let c:=deckCode (allCode P.view) tr k
  let u:Fin 4:=if exit_ then 3 else 0
  have bound:P.code.m+4*i.val+u.val<c.m:=by
    have ground:c.m=P.code.m+4*k:=deck_slots _ _ _
    have hi:i.val<k:=i.isLt;have hu:=u.isLt;omega
  have slot:splitName P.code.m (4*z.val+r.val) exit_=P.code.m+4*i.val+u.val:=by cases exit_ <;>rfl
  rw [slot];change Prod.map _ _ (ends (compileCode c _) _)=_
  rw [line_old _ _ _ bound]
  have x:=deck_new (allView P.view) tr k i.val (show i.val<k from i.isLt) (Phase.fresh s p xs no) u
  have track:tr i.val=used s xs z r:=congrArg Prod.fst (data_index s xs (Phase.a s p) z r)
  rw [track] at x
  change ends c (P.code.m+4*i.val+u.val)=splitEnds (P.code.n+2*i.val) (ends P.code (P.view.e (used s xs z r))) u at x
  rw [x,host_eq]
  cases exit_
  · exact Prod.ext (F.old_name P old _) (F.d_name P old z r 0)
  · exact Prod.ext (F.d_name P old z r 1) (F.old_name P old _)

theorem ladder_read (no:xs.Nodup) (i:Fin (4*xs.length+1)) (v:Fin 14):
    ends (Phase.next s P p xs).code (ladderName P.code.m (4*xs.length) i.val v)=
    ladderArc P.code.n (4*xs.length) (host P (Phase.a s p)) (host P (Phase.b s p)) i.val v:=by
  have k:=(Growing.across_length s xs)
  let j:Fin ((Phase.seg s xs).length+1):=⟨i.val,by rw [k];exact i.isLt⟩
  have h:=xor_read P (Phase.a s p) (Phase.b s p) (Phase.seg s xs) (Growing.signals s p).property
    (Phase.fresh s p xs no) (Phase.away s p xs _) (Phase.away s p xs _) j v
  change ends (Phase.next s P p xs).code (ladderName P.code.m (Phase.seg s xs).length i.val v)=
    ladderArc P.code.n (Phase.seg s xs).length _ _ i.val v at h
  simpa only [k] using h
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.cut_read
