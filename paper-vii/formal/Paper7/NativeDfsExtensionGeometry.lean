import Paper7.NativeDfsPlacedFrozen
import Paper7.AlgebraNativeFiniteOrder

/-! The extension-expanded problem retains the original scale, tensor graph,
packet labels, precision schedule and ordinal mesh. Only the scalar order
changes. Its size need not be bounded by the number of graph wires. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsSchedule NativeDfsActive NativeDfsActive.Placed NativeNetwork NativePackets
open NativeMesh NativeShadow NativeDfsProbe NativePhysicalSlots
open PermissionCoordinateUnramified Polynomial
open scoped Polynomial

structure Profile where
  n : ℕ
  f : TruncatedProbeMenu.Base[X]
  monic : f.Monic
  deg : f.natDegree=n+1
  irred : Irreducible (f.map red)
abbrev Profile.e (p : Profile) := p.n+1
instance (p : Profile) : Fact (Irreducible (p.f.map red)) := ⟨p.irred⟩

def requested (s w : ℕ) := max (4*Nat.clog 2 s) (max (Nat.clog 2 (2*w+1)) 2)

theorem requested_room (s w : ℕ) (active_size : 2≤s) : PermissionModulusSchedule.degree s≤requested s w := by
  simp only [PermissionModulusSchedule.degree,PermissionModulusSchedule.log_,PermissionModulusSchedule.edges,max_eq_right active_size]
  exact le_max_left ..

variable (g : NativeDfsNetwork.PacketPorts.ActiveSite) (p : Profile)
theorem point_room (b : Scale g) (fits : PermissionModulusSchedule.degree g.scale≤p.e) :
    1+g.E*(2*2^g.a-1)≤2^p.e :=
  (probe_capacity g.scale g.delta g.depth g.E (by have := g.large;omega) g.active (b.scaled g)).trans
    (Nat.pow_le_pow_right (by decide) fits)

variable {R : Type} [CommRing R] (L : Left g R) (H : Right g R)
def frozen (b : Scale g) (fits : PermissionModulusSchedule.degree g.scale≤p.e) (ell : ℕ) :
    Frozen (NativeOrder.Coeff p.f ell) (net g L H) where
  a := g.a
  B := Packing.packets g.tag
  u := levels g
  ha := (b.mesh g).2.2.2
  hu := (b.mesh g).1
  hu_le := (b.mesh g).2.1
  F := pack g L H
  positive := by rw [wire_number g L H];exact (Nat.zero_le _).trans_lt g.active
  u_wires := by rw [wire_number g L H];exact (b.mesh g).2.2.1
  views t := owns g L H (Point.layer t)
  symbols t := syms g (Point.layer t)
  printed t := printed g L H _
  padding t := padding g L H _
  probes _ := meshProbes p.f ell p.e _
  separated _ := by
    apply Integral.regular p.f p.monic p.deg _ ell
    rw [wire_number g L H,pow_succ,Nat.mul_comm (2^g.a) 2,Nat.add_comm]
    exact point_room g p b fits

omit [CommRing R] in
theorem same_probes (b : Scale g) (fits : PermissionModulusSchedule.degree g.scale≤p.e) (ell : ℕ)
    (t : (frozen g p L H b fits ell).Point) :
    (frozen g p L H b fits ell).probes t=meshProbes p.f ell p.e _ := rfl

end Paper7.NativeDfsExtension
