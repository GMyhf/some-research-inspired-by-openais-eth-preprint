import Paper7.NativeDfsActiveGroup
/-! Recover the actual successor dimensions, compact incidence and
updated origin directory from the same ordinary chooser output.
Vertex creation is charged to the strictly decreasing root potential. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.PacketPorts
open NativeDfsNetwork.Directory.Creation NativePhysicalSlots.Packing NativeDfsSchedule NativeGraphLabels
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

def Group.origins (q:Group) (i:ℕ):Origin:=resolve (q.s.depth+1) q.z.origins (refs q.r q.c q.g i)
def Group.directory (q:Group):Word:=savedFile q.z.B (q.geometry.V+q.geometry.H) q.origins

theorem Group.parts (q:Group):q.records.result=Files.pair q.geometry.file q.directory:=rfl

theorem Group.rawFile:Prints Group.file (BareGraph.Data.file∘Group.geometry):=
  (Group.child.congr Group.parts).first

theorem Group.sourceBytes:Prints Group.file (BareGraph.Data.raw∘Group.geometry):=
  Group.rawFile.then_ (BareGraph.restored.reindex Group.geometry)

theorem Group.saved:Prints Group.file Group.directory:=(Group.child.congr Group.parts).second

theorem Group.dimension (j:Fin 4):Prints Group.file (fun q=>tally (q.geometry.dims j)):=
  Group.rawFile.then_ (raw_field (fun q:Group=>q.geometry.dims) (fun q=>q.geometry.raw) (by decide:4≤252) j)

def Group.potential (q:Group):ℕ:=Directory.charge (q.geometry.V+q.geometry.H) q.geometry.E

theorem Group.drops (q:Group):q.potential<Directory.charge (q.s.V+q.s.H) q.s.E:=
  Directory.original_falls _ _ _ _ _ _ q.s.x q.s.y q.d q.g q.s.pos q.s.large q.s.active q.s.left q.s.right

theorem Group.descends (q:Group) (cap:q.s.depth+Directory.charge (q.s.V+q.s.H) q.s.E≤Directory.charge q.z.rootV q.z.rootE):
    q.s.depth+1+q.potential≤Directory.charge q.z.rootV q.z.rootE:=by
  have h:=q.drops;omega

theorem Group.envelope (q:Group):8*q.geometry.E<q.s.E ∧
    (∀v,Fintype.card {e:Fin q.geometry.E//q.geometry.x e=v}≤degree q.s.scale q.s.delta) ∧
    (∀v,Fintype.card {e:Fin q.geometry.E//q.geometry.y e=v}≤degree q.s.scale q.s.delta):=
  Scan.successor_bounds _ _ _ _ _ q.s.pos q.s.large q.s.active q.s.left q.s.right q.d q.g

theorem groupAt (z:NodePoint) (g:Fin 64)
    (live:z.parent.site.depth+Directory.charge (z.parent.site.V+z.parent.site.H) z.parent.site.E≤Directory.charge z.parent.rootV z.parent.rootE):
    ∃q:Group,q.at_=z ∧ q.g=g:=by
  let s:=z.parent.site
  change s.depth+Directory.charge (s.V+s.H) s.E≤Directory.charge z.parent.rootV z.parent.rootE at live
  have current:Directory.charge (s.V+s.H) s.E≤Directory.charge z.parent.rootV z.parent.rootE:=by omega
  have h:s.depth+1≤z.parent.B:=by change s.depth+1≤Directory.charge z.parent.rootV z.parent.rootE+1;omega
  exact ⟨⟨z,g,current,h.trans_lt Nat.lt_two_pow_self⟩,rfl,rfl⟩
end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.Group.envelope
#print axioms Paper7.NativeDfsActive.Group.sourceBytes
