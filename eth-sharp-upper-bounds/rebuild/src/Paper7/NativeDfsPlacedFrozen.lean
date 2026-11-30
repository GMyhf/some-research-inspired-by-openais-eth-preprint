import Paper7.NativeDfsSitePadding
import Paper7.NativeDfsIntegralProbe
import Paper7.NativeWordJetEquivalence
/-! A live physical graph instantiates all geometric and integral
fields of the original frozen recursion. The path's edge shrink and
the declared root scale supply the probe range and positive mesh
height. Neither group injections nor probe lists are input fields. -/
noncomputable section
namespace Paper7.NativeDfsActive.Placed
open NativeNetwork NativePackets NativeDfsNetwork.PacketPorts NativeDfsSchedule NativeMesh NativeShadow NativeDfsProbe
open PermissionCoordinateUnramified PermissionModulusLift PermissionModulusSchedule
open scoped Polynomial
variable (s:ActiveSite)

def levels (s:ActiveSite):ℕ:=NativePrinted.levels (s.scale/s.delta).log2 s.depth
structure Scale (s:ActiveSite) where
  C:ℕ
  high:Depth.threshold C≤(s.scale/s.delta).log2
  path:8^s.depth*s.E≤C*s.scale

theorem Scale.mesh (b:Scale s):0<levels s ∧ levels s≤s.a ∧ levels s≤s.E ∧ 0<s.a:=by
  obtain ⟨u,ua,ue,a,_⟩:=Depth.original _ _ _ _ _ b.high s.active b.path
  exact ⟨u,ua,ue,a⟩

theorem Scale.scaled (b:Scale s):s.E≤s.scale*s.scale/2:=by
  have l:(s.scale/s.delta).log2≤s.scale:=(Nat.log2_le_self _).trans (Nat.div_le_self ..)
  have large:=b.high.trans l
  change (131072*b.C+4)^2≤s.scale at large
  have small:2*b.C≤s.scale:=by nlinarith [Nat.zero_le (b.C*b.C)]
  have h:s.E≤b.C*s.scale:=(Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide:0<8))).trans b.path
  apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
  have twice:=Nat.mul_le_mul_right s.scale small
  rw [Nat.mul_assoc] at twice;omega

def meshProbes (f:TruncatedProbeMenu.Base[X]) (ell e N:ℕ):Fin N→NativeOrder.Coeff f ell:=
  fun j=>Integral.liftPoint f ell e j.val

variable {R:Type} [CommRing R] (L:Left s R) (H:Right s R)
def frozen (b:Scale s) (ell:ℕ):Frozen (NativeOrder.Coeff (lifted s.scale) ell) (net s L H) where
  a:=s.a
  B:=NativePhysicalSlots.Packing.packets s.tag
  u:=levels s
  ha:=(b.mesh s).2.2.2
  hu:=(b.mesh s).1
  hu_le:=(b.mesh s).2.1
  F:=pack s L H
  positive:=by rw [wire_number s L H];exact (Nat.zero_le _).trans_lt s.active
  u_wires:=by rw [wire_number s L H];exact (b.mesh s).2.2.1
  views t:=owns s L H (Point.layer t)
  symbols t:=syms s (Point.layer t)
  printed t:=printed s L H _
  padding t:=padding s L H _
  probes _:=meshProbes (lifted s.scale) ell (degree s.scale) _
  separated _:=by
    let f:=lifted s.scale
    letI:Fact (Irreducible (f.map red)):=⟨irreducible s.scale⟩
    apply Integral.regular f (monic s.scale) (natDegree s.scale) _ ell
    rw [wire_number s L H]
    have room:=probe_capacity s.scale s.delta s.depth s.E (by have:=s.large;omega) s.active (b.scaled s)
    rw [pow_succ,Nat.mul_comm (2^s.a) 2,Nat.add_comm];exact room

end Paper7.NativeDfsActive.Placed
#print axioms Paper7.NativeDfsActive.Placed.frozen
