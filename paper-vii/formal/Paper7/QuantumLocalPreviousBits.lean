import Paper7.QuantumLocalPrevious
import Paper7.QuantumEndpointScan

/-! Read the incoming spin of a real segment from original boundary
bits, two-gate ranks and marks, plus the actual scattered edge word.
The last touching date is found by bounded RAM tests. -/
noncomputable section
namespace Paper7.QuantumLocalPrevious
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumEndpointFile QuantumIncidenceBank QuantumEndpointScan
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
def bitAt (b r:Term k) (s:Bool):Term k:=(b.plus ((Term.constant 4).times r)).plus (.constant (2+s.toNat))
def ports (b l d:Term k) (s:Bool):Rel k:=.ex (inc l) (.and (rank l.up d.up index) (.read (bitAt b.up index s)))
def prior (l t i:Term k):Rel k:=.ex t (any_ l.up index i.up)
def recent (b l t i:Term k) (s:Bool):Rel k:=.ex t (.and (markP l.up index i.up s)
  (.and (before l.up index t.up i.up) (ports b.up l.up index s)))
def incoming (a b l t i:Term k):Rel k:=.or (.and (.not (prior l t i)) (.read (a.plus i)))
  (.or (recent b l t i false) (recent b l t i true))
theorem prior_ {gs:List (Gate n)} (l t i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (data_:Ready gs (l.eval v) C m) (cap:t.eval v≤l.eval v) (q:Fin n) (at_:i.eval v=q.val):
    (prior l t i).holds v m C↔∃d<t.eval v,active gs d q:=by
  apply exists_congr;intro d;apply and_congr_right;intro dt
  simpa only [index_value] using any_ok l.up index i.up (extend v d) m C (by rw [Term.lifted];exact data_)
    (by rw [index_value,Term.lifted];exact dt.trans_le cap) q ((Term.lifted ..).trans at_)
theorem ports_ {gs:List (Gate n)} (b l d:Term k) (s:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (data_:Ready gs (l.eval v) C m) (small:d.eval v<l.eval v) (q:Fin n) (on_:mark gs (d.eval v) s q.val=true)
    (bits:ℕ→Bool) (stored:∀e<4*stages gs,b.eval v+e<C ∧ m (b.eval v+e:ℕ)=bits e):
    (ports b l d s).holds v m C↔bits (port_ (stages (gs.take (d.eval v))) s true)=true:=by
  let r:=stages (gs.take (d.eval v));let p:=port_ r s true
  obtain ⟨u,h,i,j,dist,g,split_,size,_⟩:=event_of_mark gs (d.eval v) s q on_
  have take_:gs.take (d.eval v)=u:=by rw [←size,split_,record,List.take_left]
  have rb:r<stages gs:=by unfold r;rw [take_,split_,record,stages_append];change stages u<stages u+(stages h+1);omega
  have span:p<4*stages gs:=by cases s <;>simp only [p,port_,Bool.toNat_true,Bool.toNat_false] <;>omega
  have rl:r≤l.eval v:=(stages_le _).trans ((List.length_take_le ..).trans small.le)
  let a:=extend v r
  have rank_ (j:ℕ) (ok:j≤l.eval v):(rank l.up d.up index).holds (extend v j) m C↔j=r:=by
    simpa only [Term.lifted,index_value] using rank_ok l.up d.up index (extend v j) m C (by rw [Term.lifted];exact data_)
      (by rw [Term.lifted,Term.lifted];exact small.le) (by rw [Term.lifted,index_value];exact ok)
  have dst:(bitAt b.up index s).eval a=b.eval v+p:=by
    simp only [bitAt,Term.plus,Term.times_value,Term.eval,Bin.eval,a,Term.lifted,index_value,p,port_,Bool.toNat_true];omega
  have read_:(Rel.read (bitAt b.up index s)).holds a m C↔bits p=true:=by
    change (_<C∧m _=true)↔_;rw [dst,and_iff_right (stored _ span).1,(stored _ span).2]
  constructor
  · rintro ⟨j,hj,jr,on_⟩;have bound:j<l.eval v+1:=hj
    have eq: j=r:=(rank_ j (by omega)).mp jr;subst j;exact read_.mp on_
  · intro yes;exact ⟨r,(show r<l.eval v+1 by omega),(rank_ r rl).mpr rfl,read_.mpr yes⟩
theorem recent_ {gs:List (Gate n)} (b l t i:Term k) (s:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (data_:Ready gs (l.eval v) C m) (cap:t.eval v≤l.eval v) (q:Fin n) (at_:i.eval v=q.val)
    (bits:ℕ→Bool) (stored:∀e<4*stages gs,b.eval v+e<C ∧ m (b.eval v+e:ℕ)=bits e):
    (recent b l t i s).holds v m C↔∃d,Latest gs (t.eval v) q d s ∧ bits (port_ (stages (gs.take d)) s true)=true:=by
  have clause (d:ℕ) (bound:d<t.eval v):let u:=extend v d
      (Rel.and (markP l.up index i.up s) (.and (before l.up index t.up i.up) (ports b.up l.up index s))).holds u m C ↔
      mark gs d s q.val=true ∧ (∀j,d<j→j<t.eval v→¬active gs j q) ∧ bits (port_ (stages (gs.take d)) s true)=true:=by
    let u:=extend v d;have R:Ready gs (l.up.eval u) C m:=by rw [Term.lifted];exact data_
    have at':i.up.eval u=q.val:=(Term.lifted ..).trans at_;have date:index.eval u=d:=index_value .. 
    have room:index.eval u<l.up.eval u:=by rw [date,Term.lifted];exact bound.trans_le cap
    dsimp only;change (_∧_∧_)↔_
    rw [mark_ok l.up index i.up s u m C R room q at',date]
    apply and_congr_right;intro used_
    have a:=before_ok l.up index t.up i.up u m C R q at'
    have b':=ports_ b.up l.up index s u m C R room q (date.symm ▸ used_) bits (by simpa only [u,Term.lifted] using stored)
    simpa only [u,Term.lifted,index_value] using and_congr a b'
  constructor
  · rintro ⟨d,dt,ok⟩;obtain ⟨live,no,yes⟩:=(clause d dt).mp ok;exact ⟨d,⟨dt,live,no⟩,yes⟩
  · rintro ⟨d,⟨dt,live,no⟩,yes⟩;exact ⟨d,dt,(clause d dt).mpr ⟨live,no,yes⟩⟩
theorem read_exact {gs:List (Gate n)} (x:Basis n) (a b l t i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (data_:Ready gs (l.eval v) C m) (cap:t.eval v≤l.eval v) (q:Fin n) (at_:i.eval v=q.val)
    (basis:a.eval v+q.val<C ∧ m (a.eval v+q.val:ℕ)=x q) (bits:ℕ→Bool) (stored:∀e<4*stages gs,b.eval v+e<C ∧ m (b.eval v+e:ℕ)=bits e):
    (incoming a b l t i).holds v m C↔((prepared (gs.take (t.eval v)) x).2.start q).read bits=true:=by
  rw [←actual];change ((¬_∧((a.eval v+i.eval v<C)∧m (a.eval v+i.eval v:ℕ)=true)) ∨ (_∨_))↔_
  rw [prior_ l t i v m C data_ cap q at_,at_,and_iff_right basis.1,basis.2,
    recent_ b l t i false v m C data_ cap q at_ bits stored,recent_ b l t i true v m C data_ cap q at_ bits stored]
  unfold read;apply or_congr_right
  constructor
  · rintro (⟨d,h,yes⟩|⟨d,h,yes⟩)
    · exact ⟨d,false,h,yes⟩
    · exact ⟨d,true,h,yes⟩
  · rintro ⟨d,s,h,yes⟩;cases s with | false=>exact Or.inl ⟨d,h,yes⟩ | true=>exact Or.inr ⟨d,h,yes⟩
#print axioms read_exact
end Paper7.QuantumLocalPrevious
end
