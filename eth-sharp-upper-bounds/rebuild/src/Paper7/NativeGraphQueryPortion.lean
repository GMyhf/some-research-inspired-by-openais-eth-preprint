import Paper7.NativeGraphQueryBank

/-! The generated geometry printer can run in a protected subroutine
and contribute its exact binary substring to a larger query file. -/
namespace Paper7.NativeGraphQuery
open NativeGraphTable NativeGraphLabels NativeGraphProgram NativeGraphMeasure NativeGraphTrial NativeGraphWriter NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree PermissionBareRecordRelation PermissionBarePhysicalField

def chunk:Plan 9:=portion source.up.up u.up.up u.up.up index.up index (Term.var (k:=7) 3).up.up (Term.var (k:=7) 4).up.up (Term.var (k:=7) 5).up.up
noncomputable def bytes_ (x:Fin E→Fin V) (y:Fin E→Fin B) (a:ℕ) (Y X:Fin E→Bool):List Bool:=
  let tag:=graphTag x y a;geometry (placement tag) Y X++NativePhysicalSlots.File.words (labels tag)

theorem original_chunk (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool) (ws:W a≤E+1) (density:packets (graphTag x y a)≤3*E):
    let v:=widths E V B a;let m:=rows 0 (memory (rawEdges x y Y X)) (whole.rows v);let P:=packets (graphTag x y a)
    text_ (u.eval v) m (end_.eval v) chunk (extend (extend v P) P.size)=bytes_ x y a Y X:=by
  let tag:=graphTag x y a;let v:=widths E V B a;let P:=packets tag
  let m:=rows 0 (memory (rawEdges x y Y X)) (whole.rows v);let C:=end_.eval v;let lim:=u.eval v;let z:=extend (extend v P) P.size
  have Uv:lim=sum_ E V B a:=budget_ ..
  obtain ⟨ready,pw,keep⟩:=prepared (a:=a) x y Y X
  change Ready source v m C a x y at ready;change Powers m lim lim C at pw
  change P≤3*E at density
  have PP:P<lim:=by rw [Uv];unfold sum_;have h:=Nat.mul_le_mul_left E (by omega:2≤V+B+2);omega
  have W_:W a<lim:=by rw [Uv];unfold sum_;omega
  have sp:2^a<lim:=(Nat.pow_le_pow_left (by decide:2≤64) a).trans_lt W_
  have vr:E≤lim ∧ a≤lim ∧ 64≤lim:=by rw [Uv];unfold sum_;omega
  have data_:(rawEdges x y Y X).length≤lim:=by
    rw [raw_size,Uv];unfold sum_;have vs:V.size≤V:=Nat.size_le.mpr Nat.lt_two_pow_self
    have bs:B.size≤B:=Nat.size_le.mpr Nat.lt_two_pow_self
    exact (Nat.mul_le_mul_left E (by omega:V.size+B.size+2≤V+B+2)).trans (Nat.le_add_left ..)
  have room:lim≤C:=by
    have h:PermissionExposedPublicPowers.site lim lim 0 0<C:=(pw 0 (Nat.zero_le _) 0 (Nat.zero_le _)).1
    simpa only [PermissionExposedPublicPowers.site,Cuboid.index,Nat.zero_mul,Nat.add_zero] using h.le
  have original:view m 0 (rawEdges x y Y X).length=rawEdges x y Y X:=
    (view_congr _ _ _ _ (fun j hj=>keep _ (by change _<lim;omega))).trans (memory_view _)
  let ax:=(Term.var (k:=7) 3).up.up;let vl:=(Term.var (k:=7) 4).up.up;let cl:=(Term.var (k:=7) 5).up.up
  have b:u.up.up.eval z=lim:=by simp only [z,Term.lifted];rfl
  have grid:Powers m (u.up.up.eval z) (u.up.up.eval z) C:=by rw [b];exact pw
  have ed:=all_edges source.up.up u.up.up u.up.up index ax vl cl z m C lim x y Y X ((ready.lifted P).lifted P.size) grid b vr.1
    (by simp only [vl,z,Term.lifted];rfl) (by simp only [cl,z,Term.lifted];rfl) (by simp only [ax,z,Term.lifted];rfl)
    (index_value ..) PP sp (by omega) (data_.trans room) original
  have sy:=all_symbols source.up.up u.up.up u.up.up index.up ax z m C lim x y ((ready.lifted P).lifted P.size) grid b vr.2.2 W_.le
    (by rw [Term.lifted,index_value]) (by simp only [ax,z,Term.lifted];rfl) (by rw [Term.lifted,index_value];exact PP.le) vr.2.1
  exact congrArg₂ List.append ed sy

def bind_ (lim:Term k) (r:Rel (k+1)) (body:Plan (k+1)):Plan k:=select_ (.and (.pure_ (less index lim.up)) r) body
theorem bound_choice (lim:Term k) (r:Rel (k+1)) (body:Plan (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (H total x:ℕ)
    (fit:x<lim.eval v) (lo:lim.eval v≤total) (correct:∀j<lim.eval v,r.holds (extend v j) m H↔j=x):
    text_ total m H (bind_ lim r body) v=text_ total m H body (extend v x):=by
  apply selected_ _ _ total m H x v (fit.trans_le lo);intro j _
  change (less index lim.up).holds (extend v j) ∧ r.holds (extend v j) m H↔_
  rw [less_,index_value,Term.lifted]
  by_cases hj:j<lim.eval v
  · rw [and_iff_right hj,correct _ hj]
  · exact iff_of_false (fun h=>hj h.1) (fun h=>hj (h ▸ fit))
end Paper7.NativeGraphQuery
#print axioms Paper7.NativeGraphQuery.original_chunk
