import Paper7.NativeBarrierRootMeaning
import Paper7.NativeBarrierNumbering
import Paper7.NativeBarrierPopulation

/-! Instantiate the complete root acquisition with the original ceiling
logarithm, its original full-packet multiplicity and jet length one.
The point-space and Hermite side conditions are derived from those
parameters; they are not additional assumptions on the original family. -/
noncomputable section
namespace Paper7.NativeBarrierFamily
open NativeBarrierRecovery NativeBarrier NativeBarrierGeometry NativePackets
open NativeDfsControl.Files

structure Index where
  h:ℕ
  large:4≤h
  active:0<exponent h

def Index.u (x:Index):ℕ:=logarithm x.h/131072
def Index.k (x:Index):ℕ:=exponent x.h-1

theorem Index.k_value (x:Index):x.k+1=exponent x.h:=Nat.sub_add_cancel x.active

theorem Index.u_positive (x:Index):0<x.u:=by
  have h:=x.active
  unfold exponent at h
  unfold Index.u
  omega

def root (x:Index) (bits:Ports x.h→Bool):Root where
  s:=x.h^2
  h:=x.h
  k:=x.k
  c:=copies x.h
  u:=x.u
  p:=precision x.h
  ell:=1
  γ:=fun _=>1
  copies:=reserve x.h x.large
  switch:=bits
  p_positive:=Nat.zero_lt_succ _
  ell_positive:=by decide

theorem full_wires (a r b:ℕ):
    wires (SourceSeats.full a (NativeBarrierSeats.pages a r b))=r^a*r^a*b*2^a:=by
  simp [wires,SourceSeats.full]

theorem root_mass (x:Index) (bits:Ports x.h→Bool):(root x bits).M=mass x.h:=by
  change wires (SourceSeats.full (x.k+1) (NativeBarrierSeats.pages (x.k+1) 64 (copies x.h)))=_
  rw [full_wires,x.k_value]
  unfold mass classes height packet
  rw [two_mul,pow_add]
  ring

theorem packet_le_mass (x:Index):packet x.h≤mass x.h:=by
  have enough:=NativeBarrierGeometry.capacity x.h x.large
  have cp:1≤copies x.h:=by have:=x.large;omega
  have cl:1≤classes x.h:=by change 0<(64:ℕ)^(2*exponent x.h);positivity
  unfold mass height
  calc
    packet x.h≤packet x.h*copies x.h:=Nat.le_mul_of_pos_right _ cp
    _≤classes x.h*(packet x.h*copies x.h):=Nat.le_mul_of_pos_left _ cl

theorem u_le_mass (x:Index):x.u≤mass x.h:=by
  have small:x.u≤exponent x.h:=by unfold Index.u exponent;omega
  exact small.trans ((Nat.lt_two_pow_self.le).trans (packet_le_mass x))

theorem room_of_scale (s M a:ℕ) (large:2≤s) (pos:0<M) (mass_:M≤s) (grid:2^a≤M):
    M*(2*2^a-1)+1≤2^(PermissionModulusSchedule.degree s):=by
  have twice:2*M≤s*s:=by nlinarith
  have numerator:M*(2*2^a-1)+1≤(2*M)*(2*M):=by
    have small:=Nat.mul_le_mul_left M (show 2*2^a-1≤2*M by omega)
    nlinarith
  have edge:s≤PermissionModulusSchedule.edges s:=Nat.le_max_right _ _
  have cap:PermissionModulusSchedule.edges s≤2^PermissionModulusSchedule.log_ s:=
    Nat.le_pow_clog (by decide) _
  have power:2^(PermissionModulusSchedule.degree s)=(2^PermissionModulusSchedule.log_ s)^4:=by
    unfold PermissionModulusSchedule.degree
    rw [Nat.mul_comm,pow_mul]
  apply numerator.trans
  rw [power]
  calc
    (2*M)*(2*M)≤(s*s)*(s*s):=Nat.mul_le_mul twice twice
    _=s^4:=by ring
    _≤(2^PermissionModulusSchedule.log_ s)^4:=Nat.pow_le_pow_left (edge.trans cap) 4

theorem original_room (x:Index) (bits:Ports x.h→Bool):
    (root x bits).N≤2^(PermissionModulusSchedule.degree (root x bits).s):=by
  change (root x bits).M*(2*2^(x.k+1)-1)+1≤2^(PermissionModulusSchedule.degree (x.h^2))
  rw [root_mass,x.k_value]
  have grid:2^exponent x.h≤mass x.h:=packet_le_mass x
  apply room_of_scale
  · have:=x.large;nlinarith
  · exact (Nat.two_pow_pos _).trans_le grid
  · exact (size x.h x.large).1
  · exact grid

def problem (x:Index) (bits:Ports x.h→Bool):Problem where
  root:=root x bits
  room:=original_room x bits
  small:=by change x.u≤x.k+1;rw [x.k_value];unfold Index.u exponent;omega

def admissible (x:Index) (bits:Ports x.h→Bool):Admissible:=
  ⟨problem x bits,x.u_positive,by change x.u≤(root x bits).M;rw [root_mass];exact u_le_mass x⟩

abbrev Input_:=Σx:Index,Ports x.h→Bool

theorem original:
    Computes (fun i:Input_=>(root i.1 i.2).source) (fun i=>(root i.1 i.2).answer):=
  NativeBarrierRecovery.original_answer.reindex (fun i:Input_=>admissible i.1 i.2)

end Paper7.NativeBarrierFamily
#print axioms Paper7.NativeBarrierFamily.original
