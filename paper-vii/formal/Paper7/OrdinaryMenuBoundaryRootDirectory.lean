import Paper7.OrdinaryMenuBoundaryRootSite

/-! Write the genuine positive-only root geometry, then run the
ordinary graph bootstrap to obtain the parent header. Every edge
row refers to the ordinal of its own two printed endpoints. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
open LiteralFiles LiteralFiles.Layout NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical MainUniform.Numbers NativeDfsActive NativeDfsActive.History
open NativeDfsNetwork.PacketPorts NativePhysicalSlots NativePhysicalSlots.File
open NativeGraphLabels NativeGraphTrial NativeDfsLagrange.Original NativePublicNumbers
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
variable {δ : ℕ} (three : 3≤δ)

private theorem dimensions (i:Fin 7):Num (raw (δ:=δ)) (fun j=>(graph three j).fields i):=by
  fin_cases i
  · exact LiteralFiles.Layout.cells.reindex (fun j:Job (δ:=δ)=>j.l)
  · exact (widths three).1
  · exact (widths three).2.1
  · exact LiteralFiles.Layout.measure.reindex (fun j:Job (δ:=δ)=>j.l)
  · exact constant _ (tally 1)
  · exact (n_.reindex (fun j:Job (δ:=δ)=>j.l.p)).successor
  · exact constant _ (tally 1)

private theorem pointer (b:Bool) : Num (indexed (raw (δ:=δ)) (fun j=>j.l.M))
    (fun q:At (fun j:Job (δ:=δ)=>j.l.M)=>if b then (lxName three q.1 q.2).val else (ryName three q.1 q.2).val):=by
  let E:=fun j:Job (δ:=δ)=>j.l.M
  let S:=indexed raw E
  let e:=fun q:At E=>(⟨geometry q.1 three,edge three q.1 q.2⟩:Physical.Port)
  have chart:Prints S (Physical.port∘e):=
    ((copy S).first.then_ ((geometry_file three).reindex Sigma.fst)).both (copy S).second
  exact chart.then_ ((Physical.incidence b).reindex e)

private theorem bare_rows {A:Type} (s:A→Word) (g:A→OriginalGraph)
    (vertices:Num s (fun a=>(g a).V)) (clauses:Num s (fun a=>(g a).H))
    (left_:Num (indexed s (fun a=>(g a).E)) (fun q:At (fun a=>(g a).E)=>((g q.1).x q.2).val))
    (right_:Num (indexed s (fun a=>(g a).E)) (fun q:At (fun a=>(g a).E)=>((g q.1).y q.2).val)):
    Prints (indexed s (fun a=>(g a).E)) (fun q:At (fun a=>(g a).E)=>edgeRow
      (endpoints (g q.1).x (g q.1).y) (fun _=>false) (fun _=>false) q.2.val):=by
  let E:=fun a=>(g a).E
  let S:=indexed s E
  let lhs:=binaryId S (fun q:At E=>(g q.1).V.size) (fun q=>((g q.1).x q.2).val)
    ((copy S).first.then_ ((width_ vertices).reindex Sigma.fst)) left_
    (fun q=>((g q.1).x q.2).isLt.trans_le (Nat.lt_size_self _).le)
  let rhs:=binaryId S (fun q:At E=>(g q.1).H.size) (fun q=>((g q.1).y q.2).val)
    ((copy S).first.then_ ((width_ clauses).reindex Sigma.fst)) right_
    (fun q=>((g q.1).y q.2).isLt.trans_le (Nat.lt_size_self _).le)
  apply (lhs.append (rhs.append (constant S [false,false]))).congr
  intro q
  have inside:q.2.val<(g q.1).E:=q.2.isLt
  simp only [edgeRow,edgeIndex,bitAt,Bool.false_eq_true,if_false,if_true,endpoints,dif_pos inside]
  rfl

private theorem assembled {A:Type} (s:A→Word) (g:A→OriginalGraph)
    (header:(i:Fin 7)→Num s (fun a=>(g a).fields i))
    (rows:Prints (indexed s (fun a=>(g a).E)) (fun q:At (fun a=>(g a).E)=>
      edgeRow (endpoints (g q.1).x (g q.1).y) (g q.1).Y (g q.1).X q.2.val))
    (descriptor:Prints s (OriginalGraph.descriptor∘g)):
    Prints s (OriginalGraph.source∘g):=by
  let E:=fun a=>(g a).E
  have printed:Prints s (fun a=>(g a).graph.raw):=by
    apply (ChoiceGrid.collect s E (fun a i=>edgeRow (endpoints (g a).x (g a).y)
      (g a).Y (g a).X i.val) (header 0) rows).congr
    intro a
    change _=(List.range _).flatMap _
    rw [←List.map_coe_finRange,List.flatMap_map]
    rfl
  exact (tuple_written s _ header).both (printed.both descriptor)

theorem graph_file : Prints (raw (δ:=δ)) (OriginalGraph.source∘graph three) :=
  assembled _ (graph three) (dimensions three)
    (bare_rows _ (graph three) (widths three).1 (widths three).2.1 (pointer three true) (pointer three false)) (copy _)

theorem parent_file : Prints (raw (δ:=δ)) (fun j=>(parent three j).file) :=
  ((graph_file three).then_ (OriginalGraph.boot.reindex (graph three))).second

end Paper7.OrdinaryMenuPublic.Boundary.Literal.Original
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.graph_file
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Original.parent_file
