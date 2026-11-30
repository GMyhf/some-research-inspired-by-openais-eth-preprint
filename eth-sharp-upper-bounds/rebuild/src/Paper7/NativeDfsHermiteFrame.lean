import Paper7.NativeDfsMeshRunning
import Paper7.NativeDfsOriginTableContraction
import Paper7.NativeDfsPolynomialFiles
/-! Rebuild the Hermite parent's seven numerical fields from the
live graph. At a positive level the odd slot 1 is always retained,
so the existing measured schedule supplies the common height and
mesh side without any extra record in the source. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsLeaf NativeDfsSchedule NativePhysicalSlots
open NativeDfsLagrange.Original PermissionModulusSchedule
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

namespace Recovery

theorem slot_one (a u:ℕ) (hu:0<u) (au:u≤a):∃t:NativeMesh.Points a u,t.val.val=1:=by
  have powU:1<2^u:=Nat.one_lt_pow (by omega) (by decide)
  have powA:1<2^(a+1):=Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)
  let i:Fin (2^(a+1)):=⟨1,powA⟩
  have d:2^u∣2^a:=pow_dvd_pow 2 au
  have ok:Point.Menu.keep a u i=true:=by
    change decide (1%2^u≠2^a%2^u)=true
    rw [Nat.mod_eq_of_lt powU,Nat.mod_eq_zero_of_dvd d];decide
  exact ⟨⟨Point.Menu.slot i,(Point.Menu.retained i).mp ((member _ _).mpr ok)⟩,Point.Menu.val_slot i⟩

structure Live where
  parent:Parent
  ppos:0<parent.p
  upos:0<parent.u

abbrev Live.z (h:Live):=h.parent
def Live.H (h:Live):NativeDfsOrigin.Table.Parent:=
  ⟨h.z.site.E,h.z.site.a,h.z.u,h.z.p,h.z.ell*degree h.z.site.scale,h.ppos⟩
def Live.t (h:Live):h.z.points:=Classical.choose (slot_one h.z.site.a h.z.u h.upos (Point.coordinate (l:=(h.z.site.scale/h.z.site.delta).log2) (j:=h.z.site.depth)))
theorem Live.one (h:Live):h.t.val.val=1:=Classical.choose_spec (slot_one h.z.site.a h.z.u h.upos (Point.coordinate (l:=(h.z.site.scale/h.z.site.delta).log2) (j:=h.z.site.depth)))
def Live.pt (h:Live):NodePoint:=⟨h.z,h.t⟩
def Live.source (h:Live):Word:=h.z.file

theorem point_:Prints Live.source (NodePoint.file ∘ Live.pt):=by
  apply ((copy Live.source).both (constant Live.source (tally 1))).congr;intro h
  change Files.pair h.z.file (tally 1)=Files.pair h.z.file (tally h.t.val.val)
  rw [h.one]

theorem extension:Prints Live.source (fun h=>tally (degree h.z.site.scale)):=by
  let A:=fun h:Live=>(⟨h.z.site.scale,h.z.p,h.z.ell,0,Nat.two_pow_pos _⟩:Probe.Data)
  have digs (j:Fin 4):Prints Live.source (fun h=>tally ((A h).v j)):=by
    fin_cases j
    · exact (NativeDfsActive.field 3).reindex Live.parent
    · exact (NativeDfsActive.field 6).reindex Live.parent
    · exact (NativeDfsActive.field 7).reindex Live.parent
    · exact constant _ []
  have src:=tuple_written Live.source (fun h=>(A h).v) digs
  exact (src.then_ (Probe.field_n.reindex A)).successor.congr (fun h=>congrArg tally (dim h.z.site.scale).symm)

theorem coordinates:Prints Live.source (fun h=>tally h.H.C):=by
  let ns:=fun h:Live=>![h.z.ell,degree h.z.site.scale]
  have digs (j:Fin 2):Prints Live.source (fun h=>tally (ns h j)):=by
    fin_cases j
    · exact (NativeDfsActive.field 7).reindex Live.parent
    · exact extension
  exact (Files.term Live.source (by decide:2≤252) ns digs ((Term.var 0).times (.var 1))).congr (fun h=>congrArg tally (Term.times_value ..))

theorem headers (j:Fin 7):Prints Live.source (fun h=>tally (h.H.params j)):=by
  have fields (i:Fin 9):Prints Live.source (fun h=>tally (h.pt.sheet i)):=point_.then_ ((NodePoint.field i).reindex Live.pt)
  fin_cases j
  · exact (NativeDfsActive.field 0).reindex Live.parent
  · exact fields 2
  · exact fields 1
  · exact fields 0
  · exact fields 5
  · exact (NativeDfsActive.field 6).reindex Live.parent
  · exact coordinates

theorem prepared:Prints Live.source (fun h=>h.H.source):=
  Files.frame Live.source (by decide:7≤252) _ (fun _=>[]) headers (constant _ [])

structure Completed where
  parent:Live
  rows:List (NativeDfsOrigin.Table.Entry parent.H)

def Completed.problem (a:Completed):NativeDfsOrigin.Table.Problem:=⟨a.parent.H,a.rows⟩
def Completed.source (a:Completed):Word:=Files.pair a.parent.source (NativeDfsOrigin.Table.recordFile a.rows)

attribute [local irreducible] NativeDfsOrigin.Table.recordFile NativeDfsOrigin.Table.Problem.output

theorem map_left {α:Type u} {β:Type v} (v:β→α) (tail:β→Word) {a b:α→Word} (p:Prints a b):
    Prints (fun x=>Files.pair (a (v x)) (tail x)) (fun x=>Files.pair (b (v x)) (tail x)):=
  ((fst_ (a ∘ v) tail).then_ (p.reindex v)).both (snd_ (a ∘ v) tail)

attribute [local irreducible] Live.H Live.source NativeDfsOrigin.Table.Parent.source

theorem Completed.requested:Prints Completed.source (fun a=>a.problem.source):=
  map_left Completed.parent (fun a:Completed=>NativeDfsOrigin.Table.recordFile a.rows) prepared

theorem recovered:Computes NativeDfsOrigin.Table.Problem.source NativeDfsOrigin.Table.Problem.output:=
  NativeDfsOrigin.Table.Problem.ordinary

theorem complete_bit {α:Type u} {f g:α→Word} (P:Computes f g):Computes f (fun i=>(Event.complete (g i)).code):=
  Computes.append (constant f [true]).computes P

attribute [local irreducible] Completed.source NativeDfsOrigin.Table.Problem.source Completed.problem

theorem collected:Computes Completed.source (fun a=>(Event.complete a.problem.output).code):=
  complete_bit (Computes.then_ Completed.requested.computes (Computes.reindex recovered Completed.problem))

end Recovery
end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.Recovery.collected
