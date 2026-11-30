import Paper7.AlgebraPermissionRightSourceAddress
import Paper7.PermissionBareRecordTable

/-! Print one complete native oriented address per actual physical
wire. Field width is a public parameter, so the file contains exactly
M times the compact address width bits. -/
namespace Paper7.PermissionRightDensePorts
open SourceSeats PermissionUniversalSeats PermissionRightPageNumber PermissionRightPortNumber
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter BooleanTree
open NativeBinary PermissionBareRecordTable PermissionBareSegmentAddress
def total (a c w:Term n):=((a.times a).times c).times w
def test (h a c w:Term n):=
  (PermissionRightSourceAddress.program a.up c.up w.up
    (PermissionRightNumberField.program h.up a.up c.up w.up index)).test
def program (h a c w bits base:Term n):Family n:=
  PermissionBareRecordTable.program (test h a c w) (total a c w) (total a c w) bits base
noncomputable def location {k:ℕ} (room:2*h≤C b) (r:ℕ):ℕ:=
  if hr:r<count k b then addr ((positions (zero_ k) (PermissionRightPageNumber.assign b h room))
    ((PermissionRightWireOrder.order room).symm ⟨r,hr⟩)) else 0

theorem bounded (room:2*h≤C b) (r:ℕ) (hr:r<count k b):location (k:=k) room r<count k b:=by
  rw [location,dif_pos hr]
  let s:Seat (k+2) 64 b:=positions (zero_ k) (PermissionRightPageNumber.assign b h room) ((PermissionRightWireOrder.order room).symm ⟨r,hr⟩)
  have bound:addr s<A k*A k*(C b*L k):=(DNNF.Explicit.NativeLayout.dense _ _ (DNNF.Explicit.NativeLayout.rawSeat _ _ s)).isLt
  exact bound.trans_eq (by unfold count;ac_rfl)

theorem computed (H AA CC WW bits base:Term n) (env:Fin n→ℕ) (m:ℤ→Bool) (room:2*h≤C b)
    (hh:H.eval env=h) (aa:AA.eval env=A k) (cc:CC.eval env=C b) (ww:WW.eval env=L k)
    (positive:0<C b) (fit:count k b≤2^(bits.eval env)):
    PermissionExposedWriting.Writes ((PermissionBareRecordTable.limit base (total AA CC WW) bits).eval env)
    (base.eval env) (fields (bits.eval env) (location (k:=k) room) (count k b)) m
      (rows 0 m ((program H AA CC WW bits base).rows env)):=by
  have t:(total AA CC WW).eval env=count k b:=by simp only [total,Term.times_value,aa,cc,ww,count]
  have run:=PermissionBareRecordTable.checked_ (test H AA CC WW) (total AA CC WW) (total AA CC WW) bits base env m (location (k:=k) room)
    (fun i hi=>t ▸ bounded room i (t ▸ hi)) (fun i hi=>(bounded room i (t ▸ hi)).trans_le fit) (by
      intro j hj y _;let e:=extend env j;let q:=base.eval env
      let z:=(positions (zero_ k) (PermissionRightPageNumber.assign b h room)) ((PermissionRightWireOrder.order room).symm ⟨j,t ▸ hj⟩)
      have ap:AA.up.eval e=A k:=(Term.lifted ..).trans aa
      have cp:CC.up.eval e=C b:=(Term.lifted ..).trans cc
      have wp:WW.up.eval e=L k:=(Term.lifted ..).trans ww
      have hp:H.up.eval e=h:=(Term.lifted ..).trans hh
      have i:index.eval e=j:=index_value ..
      have wpos:2<L k:=by unfold L;rw [pow_add];norm_num;have:=Nat.two_pow_pos k;omega
      have packed:=PermissionRightNumberField.computed H.up AA.up CC.up WW.up index e m q
        (ap ▸ Nat.pow_pos (by decide)) (cp ▸ positive) (wp ▸ wpos)
      rw [hp,ap,cp,wp,i,PermissionRightWireOrder.all_ room j (t ▸ hj)] at packed
      have result:=PermissionRightSourceAddress.mapped z AA.up CC.up WW.up _ e m q ap cp wp packed
      rw [location,dif_pos (t ▸ hj)];exact result.2 y)
  rw [t] at run;exact run

#print axioms computed
end Paper7.PermissionRightDensePorts
