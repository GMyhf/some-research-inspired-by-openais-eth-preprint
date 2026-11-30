import Paper7.NativeBarrierAddressMeaning
import Paper7.NativeLiteralField
import Paper7.NativePhysicalStreamFile

/-! One fixed ordinary program scans the same compact packet-label
and original exponent files. It returns the actual incident bit and
never receives an expanded group bank or a precomputed zero mask. -/
noncomputable section
namespace Paper7.NativeBarrierAddress
open NativeBinary NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream
open ModeLabels SelectedRows NativeSourceProduct
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local instance] Classical.propDecidable

def labelsT (a B:Term j):Term j:=(B.times ((Term.constant 2).times a)).times (.constant 6)
def touching (a p d g:Term j):Rel j:=
  .or (NativeLiteralField.symbol (symbolAddr (.constant 0) a p d false) g)
    (NativeLiteralField.symbol (symbolAddr (.constant 0) a p d true) g)
def atPacket (a B d H K R p g:Term j):Rel j:=
  .and (touching a p d g)
    (.ex R (.ex K.up (NativeLiteralField.nonzero
      (exponentAddr (labelsT a B).up.up H.up.up K.up.up R.up.up p.up.up index.up index) H.up.up)))
def scan:Rel 7:=.ex (.var 1) (atPacket (Term.var (k:=7) 0).up (Term.var (k:=7) 1).up
  (Term.var (k:=7) 2).up (Term.var (k:=7) 5).up (Term.var (k:=7) 4).up
  (Term.var (k:=7) 3).up index (Term.var (k:=7) 6).up)
def params (a B d H K g:ℕ):Fin 7→ℕ:=![a,B,d,2^(d+1),K,H,g]
def payload (z:Pairs a B) (d:Fin a) (β:Address (symbols z d) d.val K) (H:ℕ):List Bool:=
  words z++addressFile z d β H
def capacity:Term 7:=(labelsT (.var 0) (.var 1)).plus
  (((Term.var 5).times (.var 4)).times (.var 3) |>.times (.var 1))

theorem labels_value (a B:Term j) (v:Fin j→ℕ):
    (labelsT a B).eval v=B.eval v*(2*a.eval v)*6:=by
  simp only [labelsT,Term.times_value,Term.eval]

theorem touching_ (al pk de gr:Term j) (v:Fin j→ℕ) (m:ℤ→Bool) (C:ℕ)
    (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64)
    (av:al.eval v=a) (pv:pk.eval v=p.val) (dv:de.eval v=d.val) (gv:gr.eval v=g.val)
    (room:(words z).length≤C) (raw:view m 0 (words z).length=words z):
    (touching al pk de gr).holds v m C↔(symbols z d p false=g ∨ symbols z d p true=g):=by
  have one (b:Bool):
      (NativeLiteralField.symbol (symbolAddr (.constant 0) al pk de b) gr).holds v m C↔z p b d=g:=by
    have addr:(symbolAddr (.constant 0) al pk de b).eval v=6*(p.val*(2*a)+2*d.val+b.toNat):=by
      rw [sym_addr,av,pv,dv]
      exact Nat.zero_add _
    have near:2*d.val+b.toNat<2*a:=by
      have:=d.isLt
      cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    have number:p.val*(2*a)+2*d.val+b.toNat+1≤B*(2*a):=by
      have value:=Nat.mul_le_mul_right (2*a) p.isLt
      rw [Nat.succ_mul] at value
      omega
    have fits:(symbolAddr (.constant 0) al pk de b).eval v+6≤C:=by
      rw [addr]
      rw [words_length] at room
      have value:=Nat.mul_le_mul_left 6 number
      nlinarith
    have value:=NativeLiteralField.symbol_ (symbolAddr (.constant 0) al pk de b) gr v m C (z p b d) fits
      (by rw [addr];simpa only [Nat.zero_add] using symbol_field z p d b m 0 raw)
    rw [gv] at value
    exact value.trans Fin.val_inj
  exact or_congr (one false) (one true)

theorem computed {a B K:ℕ} (z:Pairs a B) (d:Fin a)
    (β:Address (symbols z d) d.val K) (H:ℕ) (g:Fin 64)
    (width:∀p r k,exponent (symbols z d) β p r k<2^H):
    let v:=params a B d.val H K g.val
    (scan.holds v (memory (payload z d β H)) (capacity.eval v))↔Incident (symbols z d) β g:=by
  let v:=params a B d.val H K g.val
  let m:=memory (payload z d β H)
  let C:=capacity.eval v
  let R:=2^(d.val+1)
  have cap:C=B*(2*a)*6+H*K*R*B:=by
    change (labelsT (.var 0) (.var 1)).eval v+_
      =B*(2*a)*6+H*K*R*B
    rw [labels_value,Term.times_value,Term.times_value,Term.times_value]
    rfl
  have total:(payload z d β H).length=C:=by
    rw [payload,List.length_append,words_length,addressFile,exponent_length,cap]
  have seen:view m 0 ((words z)++addressFile z d β H).length=(words z)++addressFile z d β H:=memory_view _
  obtain ⟨labels,fields⟩:=view_split m 0 (words z) (addressFile z d β H) seen
  simp only [Nat.zero_add,words_length] at fields
  have labelsRoom:(words z).length≤C:=by rw [words_length,cap];omega
  have point (p:Fin B) (r:Tile d.val) (k:Fin K):
      let u:=extend (extend (extend v p.val) r.val) k.val
      (NativeLiteralField.nonzero
        (exponentAddr (labelsT (Term.var (k:=7) 0).up (Term.var (k:=7) 1).up).up.up
          (Term.var (k:=7) 5).up.up.up (Term.var (k:=7) 4).up.up.up
          (Term.var (k:=7) 3).up.up.up (index (k:=7)).up.up index.up index)
        (Term.var (k:=7) 5).up.up.up).holds u m C↔exponent (symbols z d) β p r k≠0:=by
    let u:=extend (extend (extend v p.val) r.val) k.val
    let loc:=exponentAddr (labelsT (Term.var (k:=7) 0).up (Term.var (k:=7) 1).up).up.up
      (Term.var (k:=7) 5).up.up.up (Term.var (k:=7) 4).up.up.up
      (Term.var (k:=7) 3).up.up.up (index (k:=7)).up.up index.up index
    have addr:loc.eval u=B*(2*a)*6+H*K*R*p.val+H*K*r.val+H*k.val:=by
      simp only [loc,u,addr_eval,Term.lifted,index_value,labels_value]
      rfl
    have wide:(Term.var (k:=7) 5).up.up.up.eval u=H:=by
      simp only [u,Term.lifted]
      rfl
    apply NativeLiteralField.number_nonzero loc (Term.var (k:=7) 5).up.up.up u m C _
    · rw [addr,wide,cap]
      exact field_room _ _ _ _ _ _ _ _ _ p.isLt r.isLt k.isLt le_rfl
    · rw [wide]
      exact width p r k
    · rw [addr,wide]
      exact mode_field z d β p r k H (B*(2*a)*6) m fields
  have packet (p:Fin B):
      (atPacket (Term.var (k:=7) 0).up (Term.var (k:=7) 1).up
        (Term.var (k:=7) 2).up (Term.var (k:=7) 5).up (Term.var (k:=7) 4).up
        (Term.var (k:=7) 3).up index (Term.var (k:=7) 6).up).holds (extend v p.val) m C↔
      (symbols z d p false=g ∨ symbols z d p true=g) ∧
        ∃(r:Tile d.val) (k:Fin K),exponent (symbols z d) β p r k≠0:=by
    have tags:=touching_ (Term.var (k:=7) 0).up index (Term.var (k:=7) 2).up
      (Term.var (k:=7) 6).up (extend v p.val) m C z p d g
      (by rw [Term.lifted];rfl) (index_value ..) (by rw [Term.lifted];rfl)
      (by rw [Term.lifted];rfl) labelsRoom labels
    change (_ ∧ ∃r<(Term.var (k:=7) 3).up.eval (extend v p.val),
      ∃k<(Term.var (k:=7) 4).up.up.eval (extend (extend v p.val) r),_)↔_
    rw [tags]
    simp only [Term.lifted]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨r,hr,k,hk,hit⟩
      exact ⟨⟨r,hr⟩,⟨k,hk⟩,(point p ⟨r,hr⟩ ⟨k,hk⟩).mp hit⟩
    · rintro ⟨r,k,hit⟩
      exact ⟨r.val,r.isLt,k.val,k.isLt,(point p r k).mpr hit⟩
  change (∃p<B,_)↔Incident (symbols z d) β g
  rw [compact]
  constructor
  · rintro ⟨p,hp,hit⟩
    obtain ⟨tags,r,k,pos⟩:=(packet ⟨p,hp⟩).mp hit
    exact ⟨⟨p,hp⟩,r,k,pos,tags⟩
  · rintro ⟨p,r,k,pos,tags⟩
    exact ⟨p.val,p.isLt,(packet p).mpr ⟨tags,r,k,pos⟩⟩

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,
    PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
    ∀a B K,∀(z:Pairs a B) (d:Fin a) (β:Address (symbols z d) d.val K) (H:ℕ) (g:Fin 64),
      (∀p r k,exponent (symbols z d) β p r k<2^H)→
      Fields.bits (F (RawFamily.binarySource (by decide:7≤252) (params a B d.val H K g.val) (payload z d β H)))=
        [decide (Incident (symbols z d) β g)]:=by
  obtain ⟨D,o,F,A,e,time,write⟩:=physical (by decide:7≤252) (.empty:Family 7) (put scan) (.constant 1) capacity
  refine ⟨D,o,F,A,e,time,?_⟩
  intro a B K z d β H g width
  rw [write _ _ (by change 0<1;decide),one_]
  congr 1
  exact decide_eq_decide.mpr (computed z d β H g width)

end Paper7.NativeBarrierAddress
#print axioms Paper7.NativeBarrierAddress.ordinary
