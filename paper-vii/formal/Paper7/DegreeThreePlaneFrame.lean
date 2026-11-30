import Paper7.DegreeThreePlaneFrameIndex
import Paper7.DegreeThreePlaneAnchor

/-! A common assignment of all vertex numbers of one installation
to the permanent sites of the full plane drawing. The former vertices
are preserved verbatim and every new site occurs exactly once. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
open OuterSkeleton Numeric Numeric.Trace PlaneCross
variable {n m c:ℕ} {T:ExactTable n m}
structure Frame (T:ExactTable n m) (c:ℕ) where
  occ:Fin (3*m)
  columns:Fin c↪Fin (K T)
namespace Frame
variable (F:Frame T c)
def place:Fresh c→Address T
  | .inl (b,u)=>.half b F.occ u.rev
  | .inr (j,role)=>.inside (F.columns j) (SwapTile.placeRole role)
theorem place_injective:Function.Injective F.place:=by
  rintro (⟨b,u⟩|⟨j,z⟩) (⟨a,v⟩|⟨l,w⟩) h
  · obtain ⟨q,_,r⟩:=Site.half.inj h
    exact congrArg Sum.inl (Prod.ext q (Fin.rev_injective r))
  · cases h
  · cases h
  · obtain ⟨a,b⟩:=Site.inside.inj h
    exact congrArg Sum.inr (Prod.ext (F.columns.injective a) ((SwapTile.placement_iff _ _).mp b))
theorem permanent (u:Fresh c):¬(F.place u).temporary:=by rcases u with ⟨j,r⟩|⟨j,r⟩ <;>exact id

variable {L:Type} {W:Wired L}
def name (P:Presentation W) (old:W.V→Address T) (i:ℕ):Address T:=
  if h:i<P.code.n then old (P.vertices.symm ⟨i,h⟩) else
  if h':i-P.code.n<40*c+8 then F.place ((Fresh.numbers c).symm ⟨i-P.code.n,h'⟩) else .half false F.occ 0
theorem old_name (P:Presentation W) (old:W.V→Address T) (x:W.V):F.name P old (P.view.v x)=old x:=by
  rw [name,dif_pos (P.view.v_lt x)]
  exact congrArg old (P.vertices.symm_apply_apply x)
theorem new_name (P:Presentation W) (old:W.V→Address T) (x:Fresh c):F.name P old (P.code.n+Fresh.offset x)=F.place x:=by
  rw [name,dif_neg (by omega),Nat.add_sub_cancel_left,dif_pos (Fresh.bound x)]
  exact congrArg F.place ((Fresh.numbers c).symm_apply_apply x)
theorem image (P:Presentation W) (old:W.V→Address T) (i:ℕ) (h:i<P.code.n+(40*c+8)):
    (∃v:W.V,i=P.view.v v ∧ F.name P old i=old v) ∨
      (∃x:Fresh c,i=P.code.n+Fresh.offset x ∧ F.name P old i=F.place x):=by
  by_cases past:i<P.code.n
  · let k:Fin P.code.n:=⟨i,past⟩
    let v:=P.vertices.symm k
    have hit:P.view.v v=i:=congrArg Fin.val (P.vertices.apply_symm_apply k)
    exact .inl ⟨v,hit.symm,hit ▸ F.old_name P old v⟩
  · let k:Fin (40*c+8):=⟨i-P.code.n,by omega⟩
    let x:Fresh c:=(Fresh.numbers c).symm k
    have hit:Fresh.offset x=i-P.code.n:=congrArg Fin.val ((Fresh.numbers c).apply_symm_apply k)
    have eq:i=P.code.n+Fresh.offset x:=by omega
    exact .inr ⟨x,eq,eq ▸ F.new_name P old x⟩

theorem bounded_injective (P:Presentation W) (old:W.V→Address T) (inj:Function.Injective old)
    (apart:∀v x,old v≠F.place x) (i j:ℕ) (a:i<P.code.n+(40*c+8)) (b:j<P.code.n+(40*c+8))
    (eq:F.name P old i=F.name P old j):i=j:=by
  rcases F.image P old i a with ⟨v,iv,vv⟩|⟨x,ix,xx⟩ <;>
    rcases F.image P old j b with ⟨w,jw,ww⟩|⟨y,jy,yy⟩
  · exact iv.trans ((congrArg P.view.v (inj (vv.symm.trans (eq.trans ww)))).trans jw.symm)
  · exact (apart v y (vv.symm.trans (eq.trans yy))).elim
  · exact (apart w x (ww.symm.trans (eq.symm.trans xx))).elim
  · have same:=F.place_injective (xx.symm.trans (eq.trans yy));subst y;omega

variable {U:Wired L} {ps:List (Wired.Pair L)} (s:Growing.State U ps) (P:Presentation s.net)
    (p:Wired.Pair L) (xs:List (Fin ps.length))
theorem next_size:(Phase.next s P p xs).code.n=P.code.n+(40*xs.length+8):=by
  change (compileCode (deckCode (allCode P.view) _ (Phase.seg s xs).length)
    (Passage.line _ (Phase.a s p) (Phase.b s p) (Growing.signals s p).property)).n=_
  rw [ArcBank.line_vertices,ArcBank.deck_vertices]
  simp only [Passage.line,List.length_ofFn,Growing.across_length]
  change P.code.n+2*(4*xs.length)+8*(4*xs.length+1)=_;omega
variable (F:Frame T xs.length)
def vertex (old:s.net.V→Address T) (v:(Growing.add s p xs).net.V):Address T:=F.name P old ((Phase.next s P p xs).view.v v)
theorem vertex_injective (old:s.net.V→Address T) (inj:Function.Injective old)
    (apart:∀v x,old v≠F.place x):Function.Injective (F.vertex s P p xs old):=by
  intro v w equal
  have b (u:(Growing.add s p xs).net.V):(Phase.next s P p xs).view.v u<P.code.n+(40*xs.length+8):=
    (next_size s P p xs) ▸ (Phase.next s P p xs).view.v_lt u
  exact (Phase.next s P p xs).view.v_inj (F.bounded_injective P old inj apart _ _ (b v) (b w) equal)
theorem vertex_image (old:s.net.V→Address T) (v:(Growing.add s p xs).net.V):
    (∃w:s.net.V,F.vertex s P p xs old v=old w) ∨ (∃u:Fresh xs.length,F.vertex s P p xs old v=F.place u):=by
  have cap:=(Phase.next s P p xs).view.v_lt v;rw [next_size] at cap
  rcases F.image P old _ cap with ⟨w,_,h⟩|⟨u,_,h⟩
  · exact .inl ⟨w,h⟩
  · exact .inr ⟨u,h⟩
end Frame
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.PhaseGeometry.Frame.vertex_injective
