import Paper7.AlgebraPermissionRightNumberField
import Paper7.AlgebraPermissionRightWireOrder
import Paper7.PermissionBareExposureField

/-! Recover complete, oriented row and column labels from the physical
packet, then emit the same native compact address used for actual
port records: every copy and every slot is retained. -/
namespace Paper7.PermissionRightSourceAddress
open SourceSeats PermissionRightPageNumber PermissionRightPortNumber PermissionBarePhysicalField PermissionBareSegmentAddress
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
abbrev F (n:ℕ):=PermissionBarePhysicalField.Field n
def program (A C W:Term n) (z:F n):F n:=
  let w:=input W;let a:=input A;let c:=input C;let p:=z.quot w;let x:=z.rem w
  let u:=(p.quot c).quot a;let v:=(p.quot c).rem a;let j:=p.rem c
  let left_:=turned A w x u v;let right_:=turned A w x v u
  (((right_.mul a).add left_).mul (c.mul w)).add ((j.mul w).add x)

theorem mapped (s:Seat (k+2) 64 b) (aa cc ww:Term n) (z:F n) (v:Fin n→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (wa:aa.eval v=A k) (wc:cc.eval v=C b) (ww_:ww.eval v=L k)
    (src:Exact z v m cap (seatEquiv k b s).val):Exact (program aa cc ww z) v m cap (addr s):=by
  let U:=(finFunctionFinEquiv s.1.1.1).val;let V:=(finFunctionFinEquiv s.1.1.2).val;let j:=(finProdFinEquiv s.1.2).val
  have hj:j<C b:=(finProdFinEquiv s.1.2).isLt
  have cpos:0<C b:=by omega
  have apos:0<A k:=Nat.pow_pos (by decide)
  have wpos:0<L k:=Nat.two_pow_pos _
  have a:=entered aa v m cap;rw [wa] at a
  have c:=entered cc v m cap;rw [wc] at c
  have w:=entered ww v m cap;rw [ww_] at w
  rw [seat_] at src
  have sp:=split_ (num s.1) s.2.val (L k) s.2.isLt
  have p:=src.div w wpos;rw [sp.1,numbered] at p
  have x:=src.mod w wpos;rw [sp.2] at x
  have parts:=coords (U:=U) cpos apos (finFunctionFinEquiv s.1.1.2).isLt hj
  have u:=(p.div c cpos).div a apos;have t:=(p.div c cpos).mod a apos;have cp:=p.mod c cpos
  rw [parts.1] at u;rw [parts.2.1] at t;rw [parts.2.2] at cp
  have left_:=turned_ aa s.1.1 s.2 wa w x u t
  have right_:=turned_ aa s.1.1.swap s.2 wa w x t u
  have eq:(turn s.2 s.1.1.swap).1=(cell s).2:=by funext i;change (if _ then _ else _)=(if _ then _ else _);rfl
  rw [eq] at right_
  rw [PermissionBareSegmentAddress.full]
  exact (((right_.times a).plus left_).times (c.times w)).plus ((cp.times w).plus x)

#print axioms mapped
end Paper7.PermissionRightSourceAddress
