import Paper7.NativeBarrierAddressOriginal

/-! The same original compact address is zero exactly when every
original exponent field is zero. A fixed physical scan reads those
fields directly without enumerating the mode menu. -/
noncomputable section
namespace Paper7.NativeBarrierAddress
open NativeBinary NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream
open ModeLabels SelectedRows WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local instance] Classical.propDecidable

theorem any_iff {B d n:ℕ} (s:Symbols B 64) (β:Address s d n):
    (∃g,Incident s β g)↔β≠ZeroMode.empty s d n:=by
  constructor
  · rintro ⟨g,hit⟩ zero
    rw [zero] at hit
    rcases hit with ⟨p,pos⟩|⟨p,h,v,_,pos⟩
    · exact pos rfl
    · exact pos rfl
  · intro nonzero
    by_contra no
    apply nonzero
    funext p g
    change β p g=0
    by_contra pos
    exact no ⟨g,Or.inl ⟨p,pos⟩⟩

def modeStart:Term 10:=exponentAddr (labelsT (Term.var (k:=7) 0) (Term.var (k:=7) 1)).up.up.up
  (Term.var (k:=7) 5).up.up.up (Term.var (k:=7) 4).up.up.up (Term.var (k:=7) 3).up.up.up
  (index (k:=7)).up.up index.up index
def positive:Rel 7:=.ex (.var 1) (.ex (Term.var (k:=7) 3).up (.ex (Term.var (k:=7) 4).up.up
  (NativeLiteralField.nonzero modeStart (Term.var (k:=7) 5).up.up.up)))

theorem nonzero_iff {B d n:ℕ} (s:Symbols B 64) (β:Address s d n):
    (∃(p:Fin B) (r:Tile d) (k:Fin n),exponent s β p r k≠0)↔β≠ZeroMode.empty s d n:=by
  rw [←any_iff]
  constructor
  · rintro ⟨p,r,k,pos⟩
    exact ⟨s p false,(compact s β (s p false)).mpr ⟨p,r,k,pos,Or.inl rfl⟩⟩
  · rintro ⟨g,hit⟩
    obtain ⟨p,r,k,pos,_⟩:=(compact s β g).mp hit
    exact ⟨p,r,k,pos⟩

theorem positive_computed {a B K:ℕ} (z:Pairs a B) (d:Fin a)
    (β:Address (symbols z d) d.val K) (H g:ℕ)
    (width:∀p r k,exponent (symbols z d) β p r k<2^H):
    let v:=params a B d.val H K g
    positive.holds v (memory (payload z d β H)) (capacity.eval v)↔β≠ZeroMode.empty (symbols z d) d.val K:=by
  let v:=params a B d.val H K g
  let m:=memory (payload z d β H)
  let C:=capacity.eval v
  let R:=2^(d.val+1)
  have cap:C=B*(2*a)*6+H*K*R*B:=by
    change (labelsT (.var 0) (.var 1)).eval v+_=B*(2*a)*6+H*K*R*B
    rw [labels_value,Term.times_value,Term.times_value,Term.times_value]
    rfl
  have seen:view m 0 ((words z)++addressFile z d β H).length=(words z)++addressFile z d β H:=memory_view _
  have fields: view m (B*(2*a)*6) (addressFile z d β H).length=addressFile z d β H:=by
    simpa only [Nat.zero_add,words_length] using (view_split m 0 (words z) (addressFile z d β H) seen).2
  have at_ (p:Fin B) (r:Tile d.val) (k:Fin K):
      let u:=extend (extend (extend v p.val) r.val) k.val
      (NativeLiteralField.nonzero modeStart (Term.var (k:=7) 5).up.up.up).holds u m C↔
        exponent (symbols z d) β p r k≠0:=by
    let u:=extend (extend (extend v p.val) r.val) k.val
    have addr:modeStart.eval u=B*(2*a)*6+H*K*R*p.val+H*K*r.val+H*k.val:=by
      simp only [modeStart,u,addr_eval,Term.lifted,index_value,labels_value]
      rfl
    have wide:(Term.var (k:=7) 5).up.up.up.eval u=H:=by
      simp only [u,Term.lifted]
      rfl
    apply NativeLiteralField.number_nonzero modeStart (Term.var (k:=7) 5).up.up.up u m C _
    · rw [addr,wide,cap]
      exact field_room _ _ _ _ _ _ _ _ _ p.isLt r.isLt k.isLt le_rfl
    · rw [wide]
      exact width p r k
    · rw [addr,wide]
      exact mode_field z d β p r k H (B*(2*a)*6) m fields
  change (∃p<B,∃r<2^(d.val+1),∃k<K,
    (NativeLiteralField.nonzero modeStart (Term.var (k:=7) 5).up.up.up).holds
      (extend (extend (extend v p) r) k) m C)↔_
  apply Iff.trans _ (nonzero_iff (symbols z d) β)
  constructor
  · rintro ⟨p,hp,r,hr,k,hk,hit⟩
    exact ⟨⟨p,hp⟩,⟨r,hr⟩,⟨k,hk⟩,(at_ ⟨p,hp⟩ ⟨r,hr⟩ ⟨k,hk⟩).mp hit⟩
  · rintro ⟨p,r,k,hit⟩
    exact ⟨p.val,p.isLt,r.val,r.isLt,k.val,k.isLt,(at_ p r k).mpr hit⟩

theorem positive_file:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,
    PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
    ∀a B K,∀(z:Pairs a B) (d:Fin a) (β:Address (symbols z d) d.val K) (H g:ℕ),
      (∀p r k,exponent (symbols z d) β p r k<2^H)→
      Fields.bits (F (RawFamily.binarySource (by decide:7≤252) (params a B d.val H K g) (payload z d β H)))=
        [decide (β≠ZeroMode.empty (symbols z d) d.val K)]:=by
  obtain ⟨D,o,F,A,e,time,write⟩:=physical (by decide:7≤252) (.empty:Family 7) (put positive) (.constant 1) capacity
  refine ⟨D,o,F,A,e,time,?_⟩
  intro a B K z d β H g width
  rw [write _ _ (by change 0<1;decide),one_]
  congr 1
  exact decide_eq_decide.mpr (positive_computed z d β H g width)

end Paper7.NativeBarrierAddress
#print axioms Paper7.NativeBarrierAddress.positive_file
