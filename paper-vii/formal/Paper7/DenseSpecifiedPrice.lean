import Paper7.DenseSpecifiedMachine
import Paper7.NativeDfsStoredCreationWork

/-! The actual printed point width is polynomial in the source scale.
The concrete mask/coefficient product has exponent O(L log s), including
both probes' finite-word width and the packet's target address width. -/
namespace Paper7.DenseChild.Address
open DenseCreation NativeDfsActive NativeDfsSchedule NativeMesh NativePhysicalSlots.File
open DensePacketRing
set_option maxHeartbeats 650000
set_option exponentiation.threshold 1200
variable (z:Address)

theorem geometry : let s:=z.g.s
    s.a≤z.S.log2 ∧ z.Lsize^1000≤z.S ∧ z.Lsize≤s.E ∧ s.a≤z.Lsize := by
  let s:=z.g.s
  let lam:=(s.scale/s.delta).log2
  have positive:0<lam:=by have h:=s.large;omega
  have nz:s.scale/s.delta≠0:=by intro eq;change (s.scale/s.delta).log2>0 at positive;rw [eq] at positive;contradiction
  have pos:0<s.scale:=(Nat.zero_lt_of_ne_zero nz).trans_le (Nat.div_le_self ..)
  have l:lam≤s.scale.log2:=(Nat.le_log2 pos.ne').mpr ((Nat.log2_self_le nz).trans (Nat.div_le_self ..))
  have shape:=active_grid s.scale s.delta s.depth s.E positive s.active
  have smaller:z.Lsize≤z.Lsize*64^(2*s.a):=Nat.le_mul_of_pos_right _ (by positivity)
  have big:(z.Lsize*64^(2*s.a))^1000≤z.S:=shape.1.trans (Nat.div_le_self ..)
  exact ⟨(NativePrinted.exponent_bound lam s.depth).trans l,(Nat.pow_le_pow_left smaller 1000).trans big,shape.2.2,Nat.lt_two_pow_self.le⟩

theorem width (C:ℕ) (nominal:z.root.base.p≤C*(z.S+1)) : z.w≤(C+80)*(z.S+1)^4:=by
  let t:=z.from_.t
  let m:=z.m
  let s:=z.S
  let u:=z.root.base.u
  let a:=z.g.s.a
  have g:=z.geometry
  have grid:z.Lsize≤s:=by
    have grow:z.Lsize^1≤z.Lsize^1000:=Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide)
    simpa only [pow_one] using grow.trans g.2.1
  have aS:a≤s:=g.2.2.2.trans grid
  have mm:m≤s^2:=by rw [pow_two];exact z.root.bound.trans (Nat.div_le_self ..)
  have um:u≤m:=(Point.coordinate (l:=(z.g.s.scale/z.g.s.delta).log2) (j:=z.g.s.depth)).trans (g.2.2.2.trans g.2.2.1)
  have ht:height m u≤4*m:=by unfold height;exact (Nat.div_le_self ..).trans (by omega)
  have stride:NativeBudget.scale t≤s:=(Nat.div_le_self ..).trans grid
  have first:=Nat.mul_le_mul ht stride
  have second:=Nat.mul_le_mul_left m (Nat.add_le_add_right aS 1)
  have loss:NativeBudget.extra m t≤80*m*(s+1):=by
    change 8*height m u*NativeBudget.scale t+8*m*(a+1)≤_
    nlinarith only [first,second,Nat.zero_le m,Nat.zero_le (m*s)]
  change z.root.base.p+NativeBudget.extra m t≤(C+80)*(s+1)^4
  have f:=Nat.mul_le_mul_right (s+1) (Nat.mul_le_mul_left 80 mm)
  have grow:s^2*(s+1)≤(s+1)^4:=by nlinarith only [Nat.zero_le s,Nat.zero_le (s^2),Nat.zero_le (s^3),Nat.zero_le (s^4)]
  have base:s+1≤(s+1)^4:=by simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.succ_pos s) (by decide:1≤4))
  nlinarith only [nominal,loss,f,Nat.mul_le_mul_left 80 grow,Nat.mul_le_mul_left C base]

theorem price (C:ℕ) (nominal:z.root.base.p≤C*(z.S+1)):
    z.gas≤2^(z.Lsize*((C+92)*(z.S.log2+1))) := by
  let L:=z.Lsize;let k:=z.S.log2;let d:=z.g.d.val
  have hp:=Storage.size_small (z.width C nominal)
  have ha:z.g.s.a≤k:=z.geometry.1
  have hd:d≤z.g.s.a:=z.g.d.isLt.le
  have unit_:PacketCount.bits d (z.w-1)≤(C+88)*(k+1):=by
    unfold PacketCount.bits
    change (z.w-1).size≤C+80+4*(k+1)+1 at hp
    nlinarith only [hp,ha,hd,Nat.zero_le (C*k),Nat.zero_le k]
  have incr (n:ℕ):2^n+1≤(2:ℕ)^(n+1):=by rw [pow_succ];have pos:=Nat.two_pow_pos n;omega
  have total:=Nat.mul_le_mul (incr (2*L)) (incr (L*PacketCount.bits d (z.w-1)))
  rw [←pow_add] at total
  apply total.trans (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) ?_)
  have pos:0<L:=Nat.two_pow_pos _
  nlinarith only [Nat.mul_le_mul_left L unit_,pos,Nat.zero_le (L*k)]

end Paper7.DenseChild.Address
#print axioms Paper7.DenseChild.Address.geometry
#print axioms Paper7.DenseChild.Address.width
#print axioms Paper7.DenseChild.Address.price
