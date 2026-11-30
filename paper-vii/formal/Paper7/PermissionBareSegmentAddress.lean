import Paper7.PermissionBareExposureWords
import Paper7.PermissionBarePhysicalArithmetic

/-! Split the actual dense first-fit segment number into its two
ownership words, physical copy and narrow slot. The full seat address
retains the complete copy and slot under both packet orientations. -/
namespace Paper7.PermissionBareSegmentAddress
open PermissionExposedFirstFit SourceSeats ExposureSeats DNNF.Explicit DNNF.Explicit.NativeLayout
open DNNF.Explicit.NativeSeatWords

def name (w:Word a 64):ℕ:=(finFunctionFinEquiv w).val
def seed (u:Segment k 64 b):ℕ:=(segmentID k b u).val
def addr (s:Seat a 64 b):ℕ:=(dense (64^a) (reserveCount a b) (rawSeat a b s)).val
def orient (rev:Bool) (s:Seat a 64 b):Seat a 64 b:=if rev then reverseSeat a 64 b s else s

theorem divide_pair (x H t:ℕ) (small:t<H):(x*H+t)/H=x ∧ (x*H+t)%H=t:=by
  have pos:0<H:=by omega
  rw [Nat.mul_comm x H,Nat.mul_add_div pos,Nat.div_eq_of_lt small,Nat.add_zero,
     Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small];exact ⟨rfl,rfl⟩
theorem seed_value (u:Segment k 64 b):
    seed u=(name (cell (seat u 0)).2*64^(k+2)+name (cell (seat u 0)).1)*reserveCount k b+(copyID u.1.2*2^k+u.2.val):=by
  change (dense _ _ (allSegments _ _ u)).val=_
  rw [dense_value]
  change (_*_+_)*_+((within k b).symm (u.1.2,u.2)).val=_
  rw [compact];rfl

theorem parts (u:Segment k 64 b):
    let H:=reserveCount k b;let W:=64^(k+2);let t:=2^k;let z:=seed u
    z/H%W=name (cell (seat u 0)).1 ∧ z/H/W=name (cell (seat u 0)).2 ∧
    z%H/t=copyID u.1.2 ∧ z%H%t=u.2.val:=by
  let x:=name (cell (seat u 0)).1;let y:=name (cell (seat u 0)).2
  let t:=2^k;let H:=reserveCount k b;let W:=64^(k+2)
  have z:copyID u.1.2*t+u.2.val<H:=(compact u.1.2 u.2) ▸ ((within k b).symm (u.1.2,u.2)).isLt
  have h:=divide_pair (y*W+x) H _ z
  have g:=divide_pair y W x (finFunctionFinEquiv (cell (seat u 0)).1).isLt
  have p:=divide_pair (copyID u.1.2) t u.2.val u.2.isLt
  change seed u/H%W=x ∧ seed u/H/W=y ∧ seed u%H/t=_ ∧ seed u%H%t=_
  rw [seed_value];exact ⟨(congrArg (·%W) h.1).trans g.2,(congrArg (·/W) h.1).trans g.1,
    (congrArg (·/t) h.2).trans p.1,(congrArg (·%t) h.2).trans p.2⟩

theorem full (s:Seat a 64 b):
    addr s=(name (cell s).2*64^a+name (cell s).1)*reserveCount a b+(copyID s.1.2*2^a+s.2.val):=by
  rw [addr,dense_value]
  change (_*_+_)*_+((within a b).symm (s.1.2,s.2)).val=_
  rw [compact];rfl

theorem actual (rev:Bool) (s:Seat a 64 b):
    addr (orient rev s)=(name (cell s).2*64^a+name (cell s).1)*reserveCount a b+
      (copyID s.1.2*2^a+(if rev then 2^a-(s.2.val+1) else s.2.val)):=by
  rw [full];cases rev
  · rfl
  · simp only [orient,if_true,reverse_cell];rfl

theorem height_ (k b:ℕ):reserveCount (k+2) b=4*reserveCount k b:=by
  change b*4*2^(k+2)=4*(b*4*2^k);rw [pow_add];ring

theorem agree (N:ℕ) (s:Seat (CanonicalHost.a N) 64 (NativeLayout.pages N)):
    addr s=(CanonicalHost.fullNum N s).val:=rfl

end Paper7.PermissionBareSegmentAddress
#print axioms Paper7.PermissionBareSegmentAddress.parts
#print axioms Paper7.PermissionBareSegmentAddress.actual
