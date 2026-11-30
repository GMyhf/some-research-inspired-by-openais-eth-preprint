import Paper7.NativeValueProbeDirectLaw

/-! For every old vertex use the independent Y edge assignment on
the left, X on the right, and the immutable birth metadata on both
sides. A single O1 batch returns every tensor factor at p_t. -/
noncomputable section
namespace Paper7.NativeValueOracle.ProbeOwners
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open scoped BigOperators
attribute [local irreducible] Prints Computes OneRound Stage PermissionModulusLift.lifted
set_option maxHeartbeats 1200000
set_option Elab.async false
def useMask (a:Leaf) (x y:a.assignment) (i:a.vertex):a.assignment:=if i.val<a.n.graph.V then y else x
theorem terms (a:Leaf) (x y:a.assignment):
    (∏i:a.vertex,(a.read (useMask a x y i) i).tensor)=(∏v,a.network.lval v y)*∏v,a.network.rval v x:=by
  let l:=fun v:Fin a.n.graph.V=>a.entry (Fin.castAdd a.n.graph.H v)
  let r:=fun v:Fin a.n.graph.H=>a.entry (Fin.natAdd a.n.graph.V v)
  rw [Fin.prod_univ_add];apply congrArg₂ (·*·)
  · apply Finset.prod_congr rfl;intro i _
    have h:useMask a x y (Fin.castAdd a.n.graph.H i)=y:=if_pos i.isLt
    rw [h]
    have one:=OwnerFile.combined_port a.r.geom a.entry y (Fin.castAdd a.n.graph.H i)
    change rowEntry a.n.graph.x a.n.graph.y l r y (Fin.castAdd a.n.graph.H i)=(a.read y _).tensor at one
    rw [rowEntry,Fin.addCases_left,NativeDfsLeaf.left_ports,←port_table] at one
    exact one.symm
  · apply Finset.prod_congr rfl;intro i _
    have h:useMask a x y (Fin.natAdd a.n.graph.V i)=x:=if_neg (by change ¬a.n.graph.V+i.val<a.n.graph.V;omega)
    rw [h]
    have one:=OwnerFile.combined_port a.r.geom a.entry x (Fin.natAdd a.n.graph.V i)
    change rowEntry a.n.graph.x a.n.graph.y l r x (Fin.natAdd a.n.graph.V i)=(a.read x _).tensor at one
    rw [rowEntry,Fin.addCases_right,NativeDfsLeaf.right_ports,←port_table] at one
    exact one.symm

variable {α:Type} (draw:α→ProbeDirect.Draw)
abbrev site (a:α):=ProbeRaised.atPoint (draw a).1
abbrev N (a:α):=(site draw a).n.graph.V+(site draw a).n.graph.H
abbrev Vertex:=(a:α)×Fin (N draw a)
def read_ (v:Vertex draw):Read:=
  let a:=site draw v.1;let m:=ProbeDirect.cut (draw v.1)
  a.read (useMask a m.1 m.2 v.2) v.2
def bank (a:α):Factors.Bank:=
  let l:=site draw a
  ⟨l.n.scale,l.n.p,l.n.ell,N draw a,fun j=>l.φ ((read_ draw ⟨a,j⟩).tensor)⟩
def raw (a:α):Files.Word:=ProbeDirect.rawDraw (draw a)
def request (v:Vertex draw):Files.Word:=pair (raw draw v.1) (tally v.2.val)
theorem count_:Prints (raw draw) (fun a=>tally (N draw a)):=
  (copy (raw draw)).first.then_ (((ProbeRaised.field_ 1).tallyAdd (ProbeRaised.field_ 2)).reindex (fun a=>(draw a).1))
theorem printMask:Prints (request draw) (fun v=>List.ofFn ((read_ draw v).spin)):=by
  let s:=request draw;let data:=copy s;let q:=fun v:Vertex draw=>(draw v.1).1
  have V:Prints s (fun v=>tally (site draw v.1).n.graph.V):=data.first.first.then_ ((ProbeRaised.field_ 1).reindex q)
  have side:Prints s (fun v=>[decide (v.2.val<(site draw v.1).n.graph.V)]):=by
    apply ((data.second.both V).then_ (lessThan _ _)).congr;intro v;simp only [tally,List.length_replicate]
  have flags:Prints s (fun v=>pair (List.ofFn (ProbeDirect.cut (draw v.1)).1) (List.ofFn (ProbeDirect.cut (draw v.1)).2)):=data.first.then_ (ProbeDirect.split.reindex (fun v:Vertex draw=>draw v.1))
  apply (MaskFile.choose side flags.second flags.first).congr;intro v
  by_cases h:v.2.val<(site draw v.1).n.graph.V
  · change (if decide _ then _ else _)=List.ofFn (useMask _ _ _ _);simp only [useMask,h,if_true,decide_true]
  · change (if decide _ then _ else _)=List.ofFn (useMask _ _ _ _);simp only [useMask,h,if_false,decide_false,Bool.false_eq_true]

theorem shape:Prints (raw draw) (fun a=>(bank draw a).shape.source):=by
  let ctx:=((copy (raw draw)).first.then_ (ProbeRaised.leaf_file.reindex (fun a=>(draw a).1))).second
  exact (constant (raw draw) []).both (ctx.first.both (ctx.second.first.both (ctx.second.second.first.both
    (ctx.second.second.second.first.both (constant (raw draw) [])))))

theorem factors (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (read_ draw)):
    OneRound (CountBits.oracle O) (raw draw) (fun a=>(bank draw a).staged):=by
  have all_:OneRound (CountBits.oracle O) (raw draw) (fun a=>(bank draw a).data):=by
    apply OneRound.many (raw draw) (N draw) (fun a j=>(bank draw a).row j) (count_ draw)
    let p:=copy (request draw);let q:=fun v:Vertex draw=>(draw v.1).1
    have geom:Prints (request draw) (fun v=>(site draw v.1).r.geom.file):=p.first.first.then_ ((ProbeRaised.source.then_ (Rooted.geometry.reindex (fun q=>(ProbeRaised.atPoint q).r))).reindex q)
    have src:Prints (request draw) (fun v=>(read_ draw v).q.source):=(geom.both (printMask draw)).both p.second
    exact OneRound.before src.computes (Archived.owner (read_ draw) O std roots)
  exact OneRound.left_data O std (shape draw) all_

theorem actual (a:α):(∏i,(bank draw a).factor i)=(site draw a).φ (ProbeDirect.vertices (draw a)):=by
  let l:=site draw a;let m:=ProbeDirect.cut (draw a)
  have got:=congrArg l.φ (terms l m.1 m.2)
  rw [map_prod] at got;exact got
end Paper7.NativeValueOracle.ProbeOwners
#print axioms Paper7.NativeValueOracle.ProbeOwners.factors
#print axioms Paper7.NativeValueOracle.ProbeOwners.actual
